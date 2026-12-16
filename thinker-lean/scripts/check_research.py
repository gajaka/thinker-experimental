#!/usr/bin/env python3
"""Native finite-observation integration checks, not a proof of the host or IO."""
import argparse
import copy
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

from check_cycle import module

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
EXE = LEAN / '.lake/build/bin/thinker_research'
FIX = LEAN / 'native_research/fixtures'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def batch(journals):
    r = subprocess.run([str(EXE), 'batch'], text=True, capture_output=True,
        input=''.join(json.dumps(j) + '\n' for j in journals), timeout=60)
    assert r.returncode == 0, r.stderr
    values = [json.loads(line) for line in r.stdout.splitlines()]
    assert len(values) == len(journals)
    return values


def call(*args, ok=True):
    r = subprocess.run([str(EXE), *map(str, args)], text=True, capture_output=True, timeout=30)
    if ok:
        assert r.returncode == 0, r.stderr
        return json.loads(r.stdout)
    assert r.returncode != 0, r.stdout


def journal(study, proposals=()):
    return {'schema': 'thinker-native-research-v1', 'study': copy.deepcopy(study),
            'proposals': copy.deepcopy(list(proposals))}


def proposal(study, revision, kind, **payload):
    p = json.loads((FIX/'compare.json').read_text())
    p.update(base_revision=revision, target=study['question']['id'],
             context=study['question']['context'], assumptions=study['question']['assumptions'],
             skill={'compare': 'thinker-question', 'record': 'thinker-record-observation',
                    'establish': 'thinker-establish-answer'}[kind], operation=kind,
             action={'kind': kind, **payload})
    return p


def record(study, revision, probe, value, **changes):
    obs = {'id': 'O-' + str(probe), 'probe': probe, 'value': value,
           'source': 'Exhaustive authored fixture; not a physical measurement.'}
    obs.update(changes)
    return proposal(study, revision, 'record', observation=obs)


def survivors(study, observations):
    return [r for r in study['question']['rows'] if all(
        r['left'][o['probe']] == o['value'] for o in observations)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', type=Path, required=True)
    out = ap.parse_args().out
    out.parent.mkdir(parents=True, exist_ok=True)
    report = {'status': 'RUNNING', 'scope': 'Bounded native selection/observation/answer tests; no optimal policy, model coverage or IO theorem.'}
    try:
        base = json.loads((FIX/'study.json').read_text())
        oracle_path = ROOT/'.agents/skills/thinker-question/scripts/question_analysis.py'
        graph_path = ROOT/'.agents/skills/thinker/scripts/graph.py'
        oracle = module('research_information_reference', oracle_path)
        graph = module('research_skill_reference', graph_path)
        catalog = graph.skill_catalog()
        registered = {s['name']: s['operations'] for s in catalog}
        for name, op in [('thinker-question', 'compare'), ('thinker-record-observation', 'record'),
                         ('thinker-establish-answer', 'establish')]:
            assert 'question' in registered[name][op]['targets']

        # Every binary target function on two binary probes, every actual row,
        # every availability subset. Lean chooses probes; the host only supplies
        # their fixture values. The truth row is never sent as a planning input.
        sessions = []
        for target in itertools.product('01', repeat=4):
            for truth in range(4):
                for available in ([], [0], [1], [0, 1]):
                    study = copy.deepcopy(base); study['available'] = available
                    for row, answer in zip(study['question']['rows'], target):
                        row['right'] = [answer]
                    sessions.append({'journal': journal(study), 'truth': truth, 'finished': False,
                                     'probe_count': 0})
        transitions = 0; comparisons = 0; resolved = 0; unresolved = 0
        for _ in range(4):
            pending = [s for s in sessions if not s['finished']]
            if not pending:
                break
            reports = batch([s['journal'] for s in pending])
            for session, result in zip(pending, reports):
                j = session['journal']; study = j['study']; state = result['state']
                k = state['knowledge']; rows = survivors(study, k['observations'])
                actual = study['question']['rows'][session['truth']]
                assert actual in rows
                assert state['active_worlds'] == [r['world'] for r in rows]
                answers = {tuple(r['right']) for r in rows}
                assert set(map(tuple, state['possible_answers'])) == answers
                assert state['revision'] == state['attempts'] == len(j['proposals'])
                choice = state['plan']
                if choice['kind'] == 'done':
                    assert k['answer'] == actual['right']
                    assert answers == {tuple(k['answer'])}
                    session['finished'] = True; resolved += 1
                    continue
                if choice['kind'] == 'establish':
                    assert len(answers) == 1
                    j['proposals'].append(proposal(study, state['revision'], 'establish', claimed=None))
                elif choice['kind'] == 'request_probe':
                    i = choice['probe']; assert i in study['available']
                    assert all(o['probe'] != i for o in k['observations'])
                    assert len({r['left'][i] for r in rows}) > 1
                    # Catalogue-order policy is explicit, independently check eligibility.
                    eligible = [p for p in study['available'] if len({r['left'][p] for r in rows}) > 1]
                    assert i == eligible[0]
                    new = record(study, state['revision'], i, actual['left'][i])
                    assert len(survivors(study, k['observations'] + [new['action']['observation']])) < len(rows)
                    j['proposals'].append(new); session['probe_count'] += 1
                else:
                    assert choice['kind'] == 'unresolved' and len(answers) > 1
                    assert all(len({r['left'][p] for r in rows}) == 1 for p in study['available'])
                    assert k['answer'] is None
                    session['finished'] = True; unresolved += 1
                    continue
                transitions += 1
            # Compare the maps in every current narrowed context against the
            # existing independent Python question-analysis implementation.
            compare_journals = []; expected = []
            for session, result in zip(pending, reports):
                state = result['state']; study = session['journal']['study']
                if state['knowledge']['answer'] is not None:
                    continue
                rows = survivors(study, state['knowledge']['observations'])
                worlds = [r['world'] for r in rows]
                model = {'worlds': worlds, 'contexts': {'current': worlds}, 'questions': {
                    'p0': {'meaning': 'power', 'answers': {r['world']: r['left'][0] for r in rows}},
                    'p1': {'meaning': 'clock', 'answers': {r['world']: r['left'][1] for r in rows}},
                    'goal': {'meaning': 'target', 'answers': {r['world']: r['right'][0] for r in rows}}}}
                expected.append(oracle.compare(oracle.validate(model), 'current', ['p0', 'p1'], ['goal'])['relation'])
                prefix = session['journal']['proposals'][:state['attempts']]
                compare_journals.append(journal(study, prefix + [proposal(study, state['revision'], 'compare', claimed=None)]))
            for result, relation in zip(batch(compare_journals), expected):
                assert result['state']['knowledge']['analysis'] == relation
                assert result['state']['knowledge']['answer'] is None
            comparisons += len(expected)
        assert all(s['finished'] for s in sessions)
        assert max(s['probe_count'] for s in sessions) == 2
        report.update(exhaustive_sessions=len(sessions), accepted_transitions=transitions,
                      resolved_sessions=resolved, unresolved_sessions=unresolved,
                      narrowed_context_comparisons=comparisons)

        # XOR: a first reading has no immediate target-answer gain; continuing
        # with the second reading is essential. No myopic target-gain stop.
        xor = copy.deepcopy(base)
        for r, value in zip(xor['question']['rows'], ['0','1','1','0']): r['right'] = [value]
        j = journal(xor, [record(xor, 0, 0, 'on')])
        x = batch([j])[0]['state']
        assert x['possible_answers'] == [['1'], ['0']]
        assert x['plan']['kind'] == 'request_probe' and x['plan']['probe'] == 1
        report['xor_synergy_control'] = 'PASS'

        # Rejection boundaries: reviewed, plausible requests still need the
        # executable domain contract. Rejects append history without revision.
        controls = []
        def expect(study, ps, reason): controls.append((journal(study, ps), reason))
        expect(base, [proposal(base, 0, 'establish', claimed=None)], 'unresolved_target')
        expect(base, [record(base, 0, 0, 'unknown')], 'inconsistent_observation')
        for changes in [{'source': ' '}, {'id': ''}, {'value': ''}, {'probe': 99}]:
            p = record(base, 0, 0, 'off'); p['action']['observation'].update(changes)
            expect(base, [p], 'invalid_observation')
        unavailable = copy.deepcopy(base); unavailable['available'] = []
        expect(unavailable, [record(unavailable, 0, 0, 'off')], 'invalid_observation')
        first = record(base, 0, 0, 'on')
        expect(base, [first, record(base, 1, 0, 'on')], 'invalid_observation')
        expect(base, [first, record(base, 1, 1, 'running', id='O-0')], 'invalid_observation')
        expect(base, [record(base, 0, 0, 'off'), proposal(base, 1, 'establish', claimed=['yes'])], 'incorrect_claim')
        expect(base, [proposal(base, 0, 'compare', claimed='same_information')], 'incorrect_claim')
        for key, value in [('base_revision', 1), ('target', 'other'), ('context', 'other'),
                           ('assumptions', []), ('skill', 'thinker-question'),
                           ('operation', 'compare'), ('reason', ' ')]:
            p = record(base, 0, 0, 'off'); p[key] = value
            expect(base, [p], 'precondition_failed')
        p = record(base, 0, 0, 'off'); p['before']['question']['note'] = ' '
        expect(base, [p], 'precondition_failed')
        closed = [record(base, 0, 0, 'off'), proposal(base, 1, 'establish', claimed=None)]
        expect(base, closed + [record(base, 2, 1, 'running')], 'precondition_failed')
        before_results = batch([journal(j['study'], j['proposals'][:-1]) for j, _ in controls])
        for (j, reason), result, before in zip(controls, batch([j for j, _ in controls]), before_results):
            s = result['state']; b = before['state']
            assert s['history'][-1]['decision'] == {'status': 'rejected', 'reason': reason}
            assert s['knowledge'] == b['knowledge'] and s['revision'] == b['revision']
            assert s['attempts'] == b['attempts'] + 1
        report['rejection_controls'] = len(controls)

        reviews=[]; expected=[]
        for bits in itertools.product([False, True], repeat=8):
            p = record(base, 0, 0, 'off')
            for bit, (stage, rider) in zip(bits, itertools.product(['before', 'after'], graph.RIDERS)):
                p[stage][rider]['decision'] = 'admit' if bit else 'revise'
            try:
                graph.review(p['before'], 'before'); graph.review(p['after'], 'after'); admitted=True
            except graph.Invalid: admitted=False
            reviews.append(journal(base, [p])); expected.append(admitted)
        for r, yes in zip(batch(reviews), expected): assert (r['state']['revision'] == 1) == yes
        report['review_comparisons'] = len(reviews)

        demo = journal(base, [json.loads((FIX/n).read_text()) for n in
            ['premature-answer.json', 'compare.json', 'observe-power.json', 'establish.json']])
        state = batch([demo])[0]['state']
        assert state['revision'] == 3 and state['attempts'] == 4
        assert state['knowledge']['answer'] == ['no'] and len(state['active_worlds']) == 2
        assert state['knowledge']['analysis'] is None
        assert state['history'][1]['decision']['reply']['kind'] == 'compared'
        assert len(state['history'][1]['active_worlds_before']) == 4
        assert state['history'][2]['decision']['knowledge']['analysis'] is None
        report['history_scope_and_nonunique_world_answer'] = 'PASS'

        # Feasible but false physical reading cannot be detected by a finite
        # consistency check. A deliberate test of the theorem's premise boundary.
        assert base['question']['rows'][3]['right'] == ['yes']
        assert state['knowledge']['answer'] == ['no']
        report['false_feasible_report_boundary'] = 'For actual on_running, reporting off remains consistent but gives a wrong physical answer; truthfulness is required.'
        indistinguishable = copy.deepcopy(base)
        for r in indistinguishable['question']['rows']: r['left'] = ['off', 'stopped']
        s = batch([journal(indistinguishable)])[0]['state']
        assert s['plan']['kind'] == 'unresolved' and len(s['possible_answers']) == 2
        report['indistinguishable_target_control'] = 'PASS'

        malformed=[]
        j=journal(base); j['answer']=['yes']; malformed.append(j)
        j=journal(base); j['schema']='research-graph-v1'; malformed.append(j)
        for key, value in [('rows', []), ('rows', [base['question']['rows'][0]]*2)]:
            j=journal(base); j['study']['question'][key]=value; malformed.append(j)
        for key,value in [('probes',['power','power']),('available',[2]),('available',[0,0]),('probes',['power'])]:
            j=journal(base); j['study'][key]=value; malformed.append(j)
        for change in ['extra','unknown','negative','wrong_type']:
            p=record(base,0,0,'off')
            if change=='extra': p['action']['claimed']=None
            elif change=='unknown': p['action']['kind']='invent'
            elif change=='negative': p['base_revision']=-1
            else: p['action']['observation']['probe']='zero'
            malformed.append(journal(base,[p]))
        for result in batch(malformed): assert 'error' in result
        report['malformed_inputs_rejected'] = len(malformed)

        with tempfile.TemporaryDirectory(prefix='thinker-research-') as temp:
            folder=Path(temp); path=folder/'journal.json'
            init=call('init',FIX/'study.json',path)
            assert init['state']['plan']['kind']=='request_probe'
            original=path.read_bytes()
            assert call('plan',path)['probe']==0 and path.read_bytes()==original
            for name in ['premature-answer.json','compare.json','observe-power.json','establish.json']:
                result=call('step',path,FIX/name)
            assert result['state']==state
            assert call('show',path)['state']==state
            assert call('plan',path)=={'kind':'done'}
            before=path.read_bytes()
            call('init',FIX/'study.json',path,ok=False); assert path.read_bytes()==before
            invalid=folder/'invalid.json'; invalid.write_text('{bad json')
            call('step',path,invalid,ok=False); assert path.read_bytes()==before
            lock=Path(str(path)+'.lock');lock.mkdir()
            call('step',path,FIX/'compare.json',ok=False);assert path.read_bytes()==before
            lock.rmdir(); assert not Path(str(path)+'.tmp').exists()
            (out.parent/'research-demo-journal.json').write_bytes(path.read_bytes())
            (out.parent/'research-demo-state.json').write_text(json.dumps(state,indent=2)+'\n')
        report['filesystem_check_groups']=9

        controls_dir=LEAN/'.build/native-research/negative-controls';controls_dir.mkdir(parents=True,exist_ok=True)
        setup='''import ThinkerLean.NativeResearch
open Thinker.NativeObservation Thinker.NativeResearch
def study : Study := ⟨⟨"q", "target", "purpose", "ctx", [],
  [⟨"a", ["0"], ["0"]⟩, ⟨"b", ["1"], ["1"]⟩]⟩, ["p"], [0]⟩
'''
        negatives={'Premature.lean': 'example : commonAnswer (active study Thinker.NativeObservation.initial) = some ["0"] := by decide\n',
                   'FalseReading.lean': 'example : (active study (afterObservation Thinker.NativeObservation.initial ⟨"o", 0, "0", "report"⟩)).any (fun r => r.world == "b") = true := by decide\n'}
        for name,claim in negatives.items():
            p=controls_dir/name;p.write_text(setup+claim)
            r=subprocess.run(['lake','env','lean','-DwarningAsError=true',str(p)],cwd=LEAN,text=True,capture_output=True)
            (controls_dir/(name+'.log')).write_text(r.stdout+r.stderr)
            assert r.returncode!=0 and 'false' in r.stdout,r.stdout+r.stderr
        report['false_theorem_controls_rejected']=len(negatives)
        paths=[Path(__file__), LEAN/'scripts/check_cycle.py', oracle_path,graph_path,
               ROOT/'.agents/skills/thinker/references/capabilities.json',
               ROOT/'.agents/skills/thinker-record-observation/SKILL.md',
               LEAN/'ResearchMain.lean', LEAN/'ThinkerLean/JournalIO.lean',
               *sorted((LEAN/'ThinkerLean').glob('Native*.lean')), *sorted(FIX.glob('*.json'))]
        report['input_sha256']={str(p.relative_to(ROOT)):digest(p) for p in paths}
        report['executable_sha256']=digest(EXE)
        report['status']='PASS'
    except Exception as exc:
        report.update(status='FAIL',error=repr(exc));raise
    finally:
        out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['input_sha256','executable_sha256']},indent=2))


if __name__=='__main__':
    main()
