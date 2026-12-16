"""Register one conditional valuation operation with the existing research engine."""
import json
from pathlib import Path

from .contracts import Result
from .paper_analysis import sha
from .research import Fact, Literal, Operation, Study, Handler, Registry, digest, require
from .step_value import evaluate, validate
from .store import graph
from .workspace import runtime_manifest

SKILL = 'thinker-evaluate-step'
CRITERIA = 'Compute and retain the exact one-step valuation under the declared finite models; this does not execute the recommended experiment.'
OUTCOMES = dict(progress='Retain conditional valuation and every optimal alternative.',
                inconclusive='Keep the valuation question open; missing models are not guessed.')


def seed(run, problem):
    validate(problem)
    run = Path(run).resolve()
    require(not run.exists() or not any(run.iterdir()), 'Use a fresh run directory')
    g = graph.init(run, CRITERIA, problem['question'], max_steps=4)
    path = run/'artifacts/step-value-input.json'
    graph.write_json(path, problem)
    runtime_path = run/'artifacts/runtime.json'
    graph.write_json(runtime_path, runtime_manifest())
    ev = dict(id='step-value-input-evidence', kind='evidence', context='C0', origin='Declared problem',
        title='Exact finite model and cost assumptions', content='Authored inputs, not empirical validation.',
        evidence_kind='source', locator=str(path.relative_to(run)),
        artifact=dict(path=str(path.relative_to(run)), sha256=sha(path)))
    source = dict(id='step-value-input', kind='construction', context='C0', origin='Declared problem',
        title='Decision problem', content=CRITERIA, evidence_ids=[ev['id']],
        problem=problem, runtime_sha256=sha(runtime_path))
    action = dict(id='retain-step-model', action='Retain the finite decision model', skill='thinker-insight',
        operation='construct', targets=['Q0'], expected_gain='Make the assumptions and requested calculation explicit.',
        cost='Input preparation', reason='A numerical valuation requires a loss model and observation model.',
        evidence_plan='Version the exact inputs; do not supply precomputed results.')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected=action['id'], reason=action['reason']),
        reviews={stage:{r:dict(decision='admit', note='Conditional one-step calculation over explicitly supplied assumptions only.')
                        for r in graph.RIDERS} for stage in ('before','after')},
        execution=dict(outcome='progress', summary='Retained the decision problem and its runtime version.',
                       evidence_ids=[ev['id']], skill_use=graph.skill_receipt(g, 'thinker-insight', 'construct')),
        add_nodes=[ev, source])
    graph.apply(run, packet)
    return run


class StepValueAdapter:
    def __init__(self, run):
        self.run = Path(run).resolve()

    def problem(self, g):
        nodes = {n['id']:n for n in g['nodes']}
        source = nodes['step-value-input']; ev = nodes['step-value-input-evidence']
        path = self.run/'artifacts/step-value-input.json'; runtime_path = self.run/'artifacts/runtime.json'
        require(sha(path) == ev['artifact']['sha256'], 'Input artifact changed')
        problem = json.loads(path.read_text())
        require(problem == source['problem'], 'Graph and input artifact disagree')
        require(sha(runtime_path) == source['runtime_sha256'], 'Runtime manifest changed')
        require(json.loads(runtime_path.read_text()) == runtime_manifest(), 'Runtime changed; create a new run')
        return problem

    def snapshot(self, g):
        problem = self.problem(g); identity = digest(problem)
        supports = tuple(n['id'] for n in g['nodes'] if n.get('step_value', {}).get('input_sha256') == identity
                         and n['step_value'].get('status') == 'computed')
        fact = Fact('valuation', dict(input=identity, statement=CRITERIA), supports)
        op = Operation('evaluate-step', 'Evaluate the declared experiments under model uncertainty', SKILL, 'evaluate',
            ('Q0',), 'step-value', dict(input_sha256=identity), (), ('valuation',), (), 'check', 1,
            'Compare expected decision loss and cost without assuming which model is true.',
            'Enumerate common deterministic response policies; retain every tie, exact inputs and one-step scope.', OUTCOMES)
        return Study('step-value:'+identity, CRITERIA, ((Literal('valuation'),),), (fact,), (op,))

    def evidence(self, path):
        path = path.resolve(); require(path.is_relative_to(self.run), 'Evidence outside run')
        return dict(id='step-value-evidence', kind='evidence', context='C0', origin='Executed exact skill',
            title='Conditional one-step valuation', content='Recomputable finite enumeration, not an observation of the world.',
            evidence_kind='derivation', locator=str(path.relative_to(self.run)),
            artifact=dict(path=str(path.relative_to(self.run)), sha256=sha(path)))

    def result(self, value, ev):
        nodes = [ev]; inferences = []; updates = []
        complete = value['status'] == 'computed'
        if complete:
            claim = dict(id='step-value-result', kind='claim', context='C0', origin='Exact conditional calculation',
                title='One-step experiment valuation', content=json.dumps(value, sort_keys=True),
                status='derived', evidence_ids=[ev['id']], step_value=value)
            nodes.append(claim)
            inferences.append(dict(id='step-value-inference', premise_mode='all', premises=['step-value-input'],
                conclusions=[claim['id']], evidence_ids=[ev['id']],
                rule='Finite enumeration under the input assumptions; a recommendation does not establish a scientific answer.'))
            updates.append(dict(id='Q0', reason='The conditional valuation is computed; any subsequent experiment remains separate.',
                                changes=dict(answer_status='answered', answer_ids=[claim['id']])))
        return Result('progress' if complete else 'inconclusive',
            CRITERIA if complete else value['reason'],
            dict(add_nodes=nodes, add_inferences=inferences, update_questions=updates), [ev['id']])

    def execute(self, view, op, skill, workspace):
        value = evaluate(self.problem(view.graph)); path = workspace/'step-value.json'
        graph.write_json(path, value)
        return self.result(value, self.evidence(path))

    def validate(self, view, op, result):
        require(op in self.snapshot(view.graph).operations, 'Unbound operation')
        evidence = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evidence) == 1, 'Missing or extra evidence')
        path = (self.run/evidence[0]['artifact']['path']).resolve()
        require(path.is_relative_to(self.run) and path.is_file(), 'Invalid evidence path')
        value = evaluate(self.problem(view.graph))
        require(json.loads(path.read_text()) == value, 'Valuation does not match the bound input')
        require(result == self.result(value, self.evidence(path)), 'Unsupported graph effects')

    def registry(self):
        registry = Registry()
        registry.register('step-value', Handler(((SKILL, 'evaluate'),), self.execute, self.validate))
        return registry
