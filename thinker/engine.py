"""Persistent, bounded Four Riders execution core (no model/UI integration).

Callbacks are trusted in-process components. They receive copied values, not
the engine's mutable state. This is not a filesystem or security sandbox.
Time and cancellation checks are cooperative at callback boundaries.
"""
import copy
import fcntl
import json
import math
import time
from contextlib import contextmanager
from dataclasses import asdict
from pathlib import Path

from .contracts import Limits, Plan, Result, Review, Stop, View, Skill, ReviewContext
from .store import graph as protocol, read_graph


class EngineError(ValueError):
    pass


class Halt(Exception):
    pass


def require(condition, message):
    if not condition:
        raise EngineError(message)


def nonempty(value, label):
    require(isinstance(value, str) and bool(value.strip()), label + ' must be nonempty text')


def wire(value):
    """Copy through JSON so execution records never retain live mutable aliases."""
    return json.loads(json.dumps(value, allow_nan=False))


@contextmanager
def engine_lock(run):
    with (run / '.engine.lock').open('a') as handle:
        try:
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise EngineError('Another engine is running for this research run')
        try:
            yield
        finally:
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


class Engine:
    def __init__(self, run, planner, executor, reviewer, *, limits=None,
                 completion_criteria=None, clock=time.monotonic, should_stop=None):
        self.run_dir = Path(run).resolve()
        self.planner, self.executor, self.reviewer = planner, executor, reviewer
        self.clock = clock
        self.should_stop = should_stop or (lambda: False)
        self.path = self.run_dir / 'engine.json'
        self._last_time = None
        with engine_lock(self.run_dir):
            g = read_graph(self.run_dir)
            require(g.get('protocol_version') == 2, 'Engine requires graph protocol version 2')
            if self.path.exists():
                self.state = protocol.read(self.path)
                require(self.state.get('schema_version') == 1, 'Unsupported engine state')
                if limits is not None:
                    require(asdict(limits) == self.state['limits'], 'Stored resource limits are immutable')
                if completion_criteria is not None:
                    require(completion_criteria == self.state['completion_criteria'], 'Completion criteria are immutable')
            else:
                limits = limits or Limits()
                for key in ('max_attempts', 'max_unproductive_attempts'):
                    require(type(getattr(limits, key)) is int and getattr(limits, key) > 0, 'Invalid ' + key)
                require(type(limits.max_result_revisions) is int and limits.max_result_revisions >= 0, 'Invalid revision limit')
                require(isinstance(limits.max_seconds, (int, float)) and not isinstance(limits.max_seconds, bool)
                        and math.isfinite(limits.max_seconds) and limits.max_seconds > 0, 'Invalid time limit')
                if completion_criteria is not None:
                    nonempty(completion_criteria, 'Completion criteria')
                self.state = dict(schema_version=1, limits=asdict(limits), completion_criteria=completion_criteria,
                                  status='ready', reason='Ready for a research decision.', attempts=0,
                                  actions_executed=0, unproductive=0, elapsed_seconds=0.0,
                                  start_revision=g['revision'], pending=None, feedback=[], events=[])
                self._save()

    def _save(self):
        if self._last_time is not None:
            now = self.clock()
            self.state['elapsed_seconds'] += max(0.0, now - self._last_time)
            self._last_time = now
        protocol.write_json(self.path, self.state)

    def _event(self, kind, **data):
        self.state['events'].append(dict(sequence=len(self.state['events']) + 1,
                                         kind=kind, **wire(data)))
        self._save()

    def _stop(self, status, reason):
        self.state.update(status=status, reason=reason)
        self._event('stopped', status=status, reason=reason)

    def _checkpoint(self):
        self._save()
        if self.should_stop():
            self._stop('paused', 'Stop requested; no further callback or graph admission performed.')
            raise Halt()
        if self.state['elapsed_seconds'] >= self.state['limits']['max_seconds']:
            self._stop('budget', 'Cumulative execution-time limit reached at a callback boundary.')
            raise Halt()

    def _view(self, g):
        return View(copy.deepcopy(g), self.state['attempts'],
                    dict(limits=copy.deepcopy(self.state['limits']), elapsed_seconds=self.state['elapsed_seconds'],
                         unproductive=self.state['unproductive']),
                    copy.deepcopy(self.state['events'][-30:]), copy.deepcopy(self.state['feedback']),
                    self.state['completion_criteria'])

    def _call(self, stage, fn, *args):
        self._checkpoint()
        self.state['pending']['phase'] = stage
        if stage == 'executing':
            self.state['actions_executed'] += 1
        self._event('callback_started', stage=stage, attempt=self.state['attempts'])
        result = fn(*copy.deepcopy(args))
        self._event('callback_finished', stage=stage, attempt=self.state['attempts'])
        return result

    def _skill(self, g, selected):
        name, operation = selected['skill'], selected['operation']
        entry = next(e for e in g['skills'] if e['name'] == name)
        return Skill(name, operation, (self.run_dir / entry['artifact']['path']).read_text(),
                     copy.deepcopy(entry['operations'][operation]), protocol.skill_receipt(g, name, operation),
                     str(protocol.SKILL_ROOT / name))

    def _review(self, g, context):
        reviews = {}
        for rider in protocol.RIDERS:
            entry = next(e for e in g['skills'] if e['name'] == 'thinker-' + rider)
            instructions = (self.run_dir / entry['artifact']['path']).read_text()
            r = self._call(context.stage + ':' + rider, self.reviewer.assess, rider, instructions, context)
            require(isinstance(r, Review) and r.decision in ('admit', 'revise'), 'Invalid Rider assessment')
            nonempty(r.note, 'Rider note')
            reviews[rider] = asdict(r)
            self._event('rider_assessed', stage=context.stage, rider=rider, assessment=asdict(r))
        self._event('reviewed', stage=context.stage, assessments=reviews)
        return reviews

    def _feedback(self, stage, message, details=None):
        return dict(stage=stage, message=message, details=wire(details or {}))

    def _reject(self, feedback):
        self.state['feedback'] = copy.deepcopy(feedback)
        self.state['unproductive'] += 1
        self._event('attempt_rejected', attempt=self.state['attempts'], feedback=feedback,
                    pending=self.state['pending'])
        self.state['pending'] = None
        self._save()

    @staticmethod
    def _veto(reviews):
        return [dict(rider=r, note=a['note']) for r, a in reviews.items() if a['decision'] == 'revise']

    def _packet(self, g, decision, skill, before, after, result):
        require(isinstance(result, Result), 'Executor must return a Result')
        require(isinstance(result.delta, dict), 'Result delta must be an object')
        delta_fields = {'add_contexts', 'add_nodes', 'add_relations', 'add_inferences', 'update_questions'}
        require(set(result.delta) <= delta_fields, 'Result cannot supply engine-controlled packet fields')
        packet = protocol.packet_template(g)
        packet.update(wire(result.delta))
        packet['decision'] = wire(decision)
        packet['reviews'] = dict(before=wire(before), after=wire(after))
        packet['execution'] = dict(outcome=result.outcome, summary=result.summary,
                                   evidence_ids=wire(result.evidence_ids), skill_use=wire(skill.receipt))
        return packet

    def _finish_request(self, g, request):
        require(request.status in ('partial', 'blocked', 'complete'), 'Invalid requested stop status')
        nonempty(request.reason, 'Stop reason')
        if request.status == 'complete':
            require(bool(self.state['completion_criteria']), 'No declared completion criteria; report partial instead')
            ids = request.support_ids
            require(isinstance(ids, list) and bool(ids) and len(ids) == len(set(ids)), 'Completion needs distinct supporting result IDs')
            nodes = {n['id']: n for n in g['nodes']}
            require(all(i in nodes and nodes[i]['kind'] in protocol.RESULTS
                        and nodes[i]['status'] not in ('candidate', 'refuted') for i in ids),
                    'Completion needs supported results, not question status or unsupported claims')
            context = ReviewContext('completion', self._view(g), asdict(request))
            reviews = self._review(g, context)
            if self._veto(reviews):
                self._reject([self._feedback('completion', 'Completion claim requires revision', reviews)])
                return
            # Completion is still a reviewed claim, not a mathematical truth decision.
            require(read_graph(self.run_dir) == g, 'Graph changed during completion review')
            self._checkpoint()
            self._event('completion_supported', criteria=self.state['completion_criteria'],
                        support_ids=ids, assessments=reviews)
        self.state['pending'] = None
        self._stop(request.status, request.reason)

    def _accepted(self, g, packet, recovered=False):
        journal = protocol.read(self.run_dir / 'journal.json')
        old = protocol.replay(dict(journal, events=journal['events'][:packet['base_revision']]), self.run_dir)
        changes = any(g[k] != old[k] for k in ('contexts', 'nodes', 'relations', 'inferences'))
        progress = changes and packet['execution']['outcome'] in ('progress', 'negative_result')
        self.state['unproductive'] = 0 if progress else self.state['unproductive'] + 1
        self.state['feedback'] = []
        self._event('accepted', revision=g['revision'], recovered=recovered,
                    outcome=packet['execution']['outcome'], counted_progress=bool(progress))
        self.state['pending'] = None
        self._save()

    def _cycle(self, g):
        self.state['attempts'] += 1
        self.state['pending'] = dict(attempt=self.state['attempts'], base_revision=g['revision'], phase='planning')
        self._save()
        decision = self._call('planning', self.planner.decide, self._view(g))
        self._event('decision_proposed', proposal=asdict(decision) if isinstance(decision, (Plan, Stop)) else {'invalid_type':type(decision).__name__})
        self._checkpoint()
        if isinstance(decision, Stop):
            self._finish_request(g, decision)
            return
        require(isinstance(decision, Plan), 'Planner must return a Plan or Stop')
        choice = wire(asdict(decision))
        selected = protocol.validate_decision(g, choice)
        skill = self._skill(g, selected)
        self.state['pending'].update(decision=choice, receipt=skill.receipt)
        self._event('selected', decision=choice, receipt=skill.receipt)
        before = self._review(g, ReviewContext('before', self._view(g), choice, skill))
        if self._veto(before):
            self._reject([self._feedback('before', 'Action requires revision; execution was not called', before)])
            return
        workspace = self.run_dir / ('artifacts/engine/attempt-%04d' % self.state['attempts'])
        workspace.mkdir(parents=True, exist_ok=True)
        self._checkpoint()
        require(read_graph(self.run_dir) == g, 'Graph changed before execution; replan from current state')
        try:
            result = self._call('executing', self.executor.execute, self._view(g), selected, skill, workspace)
        except (Halt, KeyboardInterrupt, SystemExit):
            raise
        except Exception as exc:
            result = Result('tool_failure', '%s: %s' % (type(exc).__name__, exc))
            self._event('execution_failed', error=result.summary)
        feedback = []
        for revision in range(self.state['limits']['max_result_revisions'] + 1):
            require(isinstance(result, Result), 'Executor must return a Result')
            self.state['pending']['result'] = wire(asdict(result))
            self._event('result_proposed', result=asdict(result), revision=revision)
            after = self._review(g, ReviewContext('after', self._view(g), choice, skill, result))
            if self._veto(after):
                feedback = [self._feedback('after', 'Result requires revision', after)]
            else:
                try:
                    packet = self._packet(g, choice, skill, before, after, result)
                    protocol.advance(g, packet, self.run_dir)
                except (protocol.Invalid, EngineError, KeyError, TypeError, ValueError, OSError) as exc:
                    feedback = [self._feedback('validation', str(exc))]
                else:
                    self._checkpoint()
                    self.state['pending']['packet'] = packet
                    self.state['pending']['phase'] = 'committing'
                    self._event('commit_prepared', base_revision=g['revision'])
                    # Journal apply replays under its own lock and rejects a stale revision.
                    # If export fails after commit, recovery recognizes the exact packet.
                    new = protocol.apply(self.run_dir, packet)
                    self._accepted(new, packet)
                    return
            if revision == self.state['limits']['max_result_revisions']:
                self._reject(feedback)
                return
            self._event('revision_requested', feedback=feedback)
            result = self._call('revising', self.executor.revise, self._view(g), selected,
                                skill, result, feedback, workspace)

    def _recover_commit(self):
        pending = self.state.get('pending') or {}
        packet = pending.get('packet')
        if packet is None:
            return False
        journal = protocol.read(self.run_dir / 'journal.json')
        revision = packet['base_revision']
        if len(journal['events']) > revision and journal['events'][revision] == packet:
            g = protocol.replay(journal, self.run_dir)
            # A saved accepted event plus a pending packet can occur between two saves.
            seen = any(e['kind'] == 'accepted' and e['revision'] == revision + 1 for e in self.state['events'])
            if not seen:
                at_commit = protocol.replay(dict(journal, events=journal['events'][:revision+1]), self.run_dir)
                self._accepted(at_commit, packet, recovered=True)
            else:
                self.state['pending'] = None
                self._save()
            protocol.export(g, self.run_dir)
            return True
        return False

    def run(self, *, resume=False):
        with engine_lock(self.run_dir):
            self.state = protocol.read(self.path)
            self._last_time = self.clock()
            try:
                recovered = self._recover_commit() if (self.state.get('pending') or {}).get('packet') else False
                if self.state['status'] == 'running':
                    if not recovered:
                        self._stop('interrupted', 'Interrupted callback or admission: execution outcome may be unknown; no automatic retry.')
                    else:
                        self.state['status'] = 'ready'
                        self._save()
                if self.state['status'] != 'ready':
                    if not resume:
                        return self.report()
                    require(self.state['status'] in ('paused', 'partial', 'blocked', 'stalled', 'interrupted', 'error'),
                            'This terminal state cannot be resumed; resource limits remain fixed')
                    # Retain the abandoned attempt in history, never replay its tool silently.
                    if self.state['pending']:
                        self._event('pending_retained', pending=self.state['pending'])
                    self.state['pending'] = None
                    self.state['unproductive'] = 0
                    self.state['feedback'].append(self._feedback('resume', 'Explicit continuation; inspect prior attempt before proposing new work'))
                    self._event('resumed')
                self.state['status'] = 'running'
                self._save()
                while self.state['status'] == 'running':
                    self._checkpoint()
                    journal = protocol.read(self.run_dir / 'journal.json')
                    g = protocol.replay(journal, self.run_dir)
                    if g['revision'] >= journal['max_steps']:
                        self._stop('budget', 'Accepted graph-step limit reached; this does not establish goal completion.')
                        break
                    if self.state['attempts'] >= self.state['limits']['max_attempts']:
                        self._stop('budget', 'Attempt limit reached, including rejected decisions and stop proposals.')
                        break
                    if self.state['unproductive'] >= self.state['limits']['max_unproductive_attempts']:
                        self._stop('stalled', 'Consecutive unproductive-attempt limit reached; inspect the retained feedback.')
                        break
                    try:
                        self._cycle(g)
                    except (Halt, KeyboardInterrupt, SystemExit):
                        raise
                    except Exception as exc:
                        if self.state['pending'] and self.state['pending'].get('phase') == 'committing':
                            if self._recover_commit():
                                self._event('post_commit_recovered', error=str(exc))
                                continue
                        self._reject([self._feedback('engine', '%s: %s' % (type(exc).__name__, exc))])
            except Halt:
                pass
            except (KeyboardInterrupt, SystemExit):
                self._stop('interrupted', 'Execution interrupted; retained draft is not automatically rerun.')
                raise
            except Exception as exc:
                self._stop('error', '%s: %s' % (type(exc).__name__, exc))
            finally:
                self._save()
                self._last_time = None
            return self.report()

    def report(self):
        g = read_graph(self.run_dir)
        return dict(status=self.state['status'], reason=self.state['reason'],
                    attempts=self.state['attempts'], actions_executed=self.state['actions_executed'],
                    accepted_steps=sum(e['kind']=='accepted' for e in self.state['events']),
                    graph_steps_since_start=g['revision']-self.state['start_revision'],
                    graph_revision=g['revision'], elapsed_seconds=self.state['elapsed_seconds'],
                    open_questions=[n['id'] for n in g['nodes'] if n['kind']=='question' and not protocol.resolved(n['answer_status'])],
                    scope='Execution control and record validation; no claim of autonomous research quality or formal correctness.')
