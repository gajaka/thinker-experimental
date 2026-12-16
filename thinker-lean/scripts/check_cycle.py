#!/usr/bin/env python3
"""Integration/differential tests of the compiled native cycle, not a proof of IO."""
import argparse
import copy
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
EXE = LEAN / '.lake/build/bin/thinker_cycle'
FIXTURES = LEAN / 'execution_cycle/fixtures'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def call(*args, ok=True):
    r = subprocess.run([str(EXE)] + list(map(str, args)), capture_output=True, text=True)
    if ok:
        assert r.returncode == 0, r.stderr
        return json.loads(r.stdout)
    assert r.returncode != 0, r.stdout
    return r.stderr


def batch(journals):
    r = subprocess.run([str(EXE), 'batch'], input=''.join(json.dumps(j)+'\n' for j in journals),
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    values = [json.loads(line) for line in r.stdout.splitlines()]
    assert len(values) == len(journals)
    return values


def journal(spec, proposals):
    return {'schema': 'thinker-lean-cycle-v1', 'spec': spec, 'proposals': proposals}


def make_spec(base, model, context, left, right):
    result = copy.deepcopy(base)
    result['context'] = context
    result['rows'] = [{'world': w,
                      'left': [model['questions'][q]['answers'][w] for q in left],
                      'right': [model['questions'][q]['answers'][w] for q in right]}
                     for w in model['contexts'][context]]
    return result


def make_proposal(base, spec):
    p = copy.deepcopy(base)
    p.update(target=spec['id'], context=spec['context'], assumptions=spec['assumptions'])
    return p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', type=Path, default=LEAN/'execution_cycle/results/integration.json')
    args = ap.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    report = {'status': 'RUNNING', 'scope': 'Native IO tests and bounded differential checks; not a universal Python refinement proof.'}
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    try:
        oracle_path = ROOT/'.agents/skills/thinker-question/scripts/question_analysis.py'
        graph_path = ROOT/'.agents/skills/thinker/scripts/graph.py'
        oracle = module('cycle_information_reference', oracle_path)
        graph = module('cycle_graph_reference', graph_path)
        base = json.loads((FIXTURES/'spec.json').read_text())
        proposal = json.loads((FIXTURES/'proposal.json').read_text())
        corpus, expected = [], []
        # All 256 pairs of binary answer maps on four declared worlds.
        for left in itertools.product('01', repeat=4):
            for right in itertools.product('01', repeat=4):
                worlds = ['w'+str(i) for i in range(4)]
                model = {'worlds': worlds, 'contexts': {'all': worlds}, 'questions': {
                    'l': {'meaning': 'left map', 'answers': dict(zip(worlds, left))},
                    'r': {'meaning': 'right map', 'answers': dict(zip(worlds, right))}}}
                oracle.validate(model)
                spec = make_spec(base, model, 'all', ['l'], ['r'])
                corpus.append(journal(spec, [make_proposal(proposal, spec)]))
                expected.append(oracle.compare(model, 'all', ['l'], ['r'])['relation'])
        # Existing authored model, including joint and constant observations.
        model_path = ROOT/'examples/question_information/model.json'
        model = oracle.validate(json.loads(model_path.read_text()))
        choices = [[], ['power'], ['power_renamed'], ['clock'], ['boot'], ['xor'], ['power', 'clock']]
        for context in ['all', 'power_absent', 'power_present']:
            for left, right in itertools.product(choices, repeat=2):
                spec = make_spec(base, model, context, left, right)
                corpus.append(journal(spec, [make_proposal(proposal, spec)]))
                expected.append(oracle.compare(model, context, left, right)['relation'])
        outcomes = batch(corpus)
        for j, expected_relation, result in zip(corpus, expected, outcomes):
            state = result['state']
            assert state['spec'] == j['spec']
            assert state['answer'] == expected_relation
            assert state['revision'] == 1 and state['attempts'] == 1
            assert state['history'][0]['decision'] == {'status': 'accepted', 'relation': expected_relation}
        report['information_comparisons'] = len(corpus)

        relations = ['same_information', 'left_strictly_refines_right', 'right_strictly_refines_left', 'incomparable']
        wrong = copy.deepcopy(corpus)
        for j, result in zip(wrong, expected):
            j['proposals'][0]['claimed'] = relations[(relations.index(result)+1) % 4]
        for result in batch(wrong):
            state = result['state']
            assert state['answer'] is None and state['revision'] == 0 and state['attempts'] == 1
            assert state['history'][0]['decision'] == {'status': 'rejected', 'reason': 'incorrect_claim'}
        report['incorrect_claims_rejected'] = len(wrong)

        # Compare all before/after Rider decisions with the existing graph gate.
        review_journals, review_expected = [], []
        for bits in itertools.product([False, True], repeat=8):
            p = copy.deepcopy(proposal)
            for index, (stage, rider) in enumerate(itertools.product(['before', 'after'], graph.RIDERS)):
                p[stage][rider]['decision'] = 'admit' if bits[index] else 'revise'
            try:
                graph.review(p['before'], 'before')
                graph.review(p['after'], 'after')
                admitted = True
            except graph.Invalid:
                admitted = False
            review_journals.append(journal(base, [p]))
            review_expected.append(admitted)
        for result, admitted in zip(batch(review_journals), review_expected):
            assert (result['state']['revision'] == 1) == admitted
        report['review_comparisons'] = len(review_journals)

        mutations = []
        for key, value in [('base_revision', 1), ('target', 'other-question'), ('context', 'other-context'),
                           ('assumptions', []), ('assumptions', base['assumptions']+['Extra assumption']),
                           ('skill', 'unknown-skill'), ('operation', 'unknown-operation'), ('reason', '  ')]:
            p = copy.deepcopy(proposal); p[key] = value
            mutations.append((key, journal(base, [p])))
        p = copy.deepcopy(proposal); p['after']['justification']['note'] = '  '
        mutations.append(('empty review note', journal(base, [p])))
        for (_, j), result in zip(mutations, batch([j for _, j in mutations])):
            state = result['state']
            assert state['spec'] == j['spec'] and state['answer'] is None
            assert state['revision'] == 0 and state['attempts'] == 1
            assert state['history'][0]['decision']['reason'] == 'precondition_failed'
        empty = copy.deepcopy(base); empty['rows'] = []
        result = batch([journal(empty, [proposal])])[0]['state']
        assert result['history'][0]['decision']['reason'] == 'empty_domain'
        report['guard_and_domain_controls'] = len(mutations)+1

        malformed = []
        j = journal(base, [copy.deepcopy(proposal)])
        j['proposals'][0]['change_meaning'] = 'silently replace the question'; malformed.append(j)
        j = journal(base, [copy.deepcopy(proposal)])
        del j['proposals'][0]['before']['insight']; malformed.append(j)
        j = journal(copy.deepcopy(base), [])
        j['spec']['rows'].append(copy.deepcopy(j['spec']['rows'][0])); malformed.append(j)
        j = journal(copy.deepcopy(base), [])
        j['spec']['rows'][0]['left'] = ['off', 'extra']; malformed.append(j)
        j = journal(base, []); j['schema'] = 'future-unknown-schema'; malformed.append(j)
        j = journal(base, [copy.deepcopy(proposal)])
        j['proposals'][0]['base_revision'] = -1; malformed.append(j)
        j = journal(base, [copy.deepcopy(proposal)])
        j['proposals'][0]['claimed'] = 'proved'; malformed.append(j)
        assert all('error' in r for r in batch(malformed))
        report['malformed_inputs_rejected'] = len(malformed)

        # Actual separate processes: init, rejected step, accepted step, restart,
        # stale step, already-answered step, write protection and bad JSON.
        with tempfile.TemporaryDirectory(prefix='thinker-native-cycle-') as tmp:
            temp = Path(tmp); path = temp/'journal.json'
            initial = call('init', FIXTURES/'spec.json', path)['state']
            assert initial['revision'] == 0 and initial['attempts'] == 0
            rejected = call('step', path, FIXTURES/'incorrect-claim.json')
            assert rejected['decision']['reason'] == 'incorrect_claim'
            accepted = call('step', path, FIXTURES/'proposal.json')
            assert accepted['decision'] == {'status': 'accepted', 'relation': 'incomparable'}
            assert accepted['state']['attempts'] == 2 and accepted['state']['revision'] == 1
            assert call('show', path)['state'] == accepted['state']
            stale = call('step', path, FIXTURES/'proposal.json')
            assert stale['decision']['reason'] == 'precondition_failed'
            p = copy.deepcopy(proposal); p['base_revision'] = 1
            other = temp/'closed.json'; other.write_text(json.dumps(p))
            closed = call('step', path, other)
            assert closed['failed_guards'] == ['question remains open']
            assert closed['state']['answer'] == 'incomparable' and closed['state']['revision'] == 1
            assert closed['state']['attempts'] == 4
            assert call('show', path)['state'] == closed['state']
            before = path.read_bytes()
            call('init', FIXTURES/'spec.json', path, ok=False)
            assert path.read_bytes() == before
            other.write_text('{malformed json')
            call('step', path, other, ok=False)
            assert path.read_bytes() == before
            lock = Path(str(path)+'.lock'); lock.mkdir()
            call('step', path, FIXTURES/'proposal.json', ok=False)
            assert path.read_bytes() == before
            lock.rmdir()
            assert not Path(str(path)+'.tmp').exists()
            # Replay refuses a forged stored answer field; it never loads answers.
            forged = json.loads(path.read_text()); forged['answer'] = 'same_information'
            other.write_text(json.dumps(forged))
            call('show', other, ok=False)
            (args.out.parent/'demo-journal.json').write_bytes(path.read_bytes())
            (args.out.parent/'demo-state.json').write_text(json.dumps(closed['state'], indent=2)+'\n')
        report['filesystem_checks'] = 10

        # Deliberately false theorem statements must fail kernel evaluation.
        controls = LEAN/'.build/execution-cycle/negative-controls'
        controls.mkdir(parents=True, exist_ok=True)
        setup = '''import ThinkerLean.ExecutionCycle
open Thinker.ExecutionCycle
def model : Spec := ⟨"q", "compare", "check", "c", [],
  [⟨"a", ["0"], ["0"]⟩, ⟨"b", ["0"], ["1"]⟩]⟩
def admit : Assessment := ⟨"admit", "reviewed"⟩
def riders : Riders := ⟨admit, admit, admit, admit⟩
def request : Proposal := ⟨0, "q", "c", [], "thinker-question", "compare",
  "finite audit", riders, riders, none⟩
'''
        negatives = {
            'WrongAnswer.lean': 'example : evaluate model = some .sameInformation := by decide\n',
            'MissingRevision.lean': 'example : (step (initial model) request).revision = 0 := by decide\n'}
        for name, statement in negatives.items():
            source = controls/name; source.write_text(setup+statement)
            r = subprocess.run(['lake','env','lean','-DwarningAsError=true',str(source)],
                               cwd=LEAN, capture_output=True, text=True)
            (controls/(name+'.log')).write_text(r.stdout+r.stderr)
            assert r.returncode != 0 and 'false' in r.stdout, r.stdout+r.stderr
        report['false_theorem_controls_rejected'] = len(negatives)
        capabilities_path = ROOT/'.agents/skills/thinker/references/capabilities.json'
        skill_path = ROOT/'.agents/skills/thinker-question/SKILL.md'
        skills = json.loads(capabilities_path.read_text())['skills']
        descriptor = next(s for s in skills if s['name'] == 'thinker-question')
        assert 'question' in descriptor['operations']['compare']['targets']
        report['native_handler'] = {'skill': 'thinker-question', 'operation': 'compare',
            'scope': 'Explicit finite answer-map comparison only; not the entire prose skill.'}
        report['input_sha256'] = {str(p.relative_to(ROOT)): digest(p) for p in
            [Path(__file__), oracle_path, graph_path, model_path, capabilities_path, skill_path,
             *sorted(FIXTURES.glob('*.json')),
             LEAN/'ThinkerLean/ExecutionCycle.lean', LEAN/'ThinkerLean/ExecutionJson.lean', LEAN/'CycleMain.lean']}
        report['executable_sha256'] = digest(EXE)
        report['status'] = 'PASS'
    except Exception as exc:
        report['status'] = 'FAIL'; report['error'] = repr(exc)
        raise
    finally:
        args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['input_sha256','executable_sha256']}, indent=2))


if __name__ == '__main__':
    main()
