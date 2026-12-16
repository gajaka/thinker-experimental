"""Joint/staged acquisition executed by Thinker's shared research engine."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import shutil

from thinker import Engine, Limits
from thinker.acquisition_research import AcquisitionResearchPlanner, state_record
from thinker.contracts import Result
from thinker.research import Fact, Handler, Literal, Operation, Registry, ResearchExecutor, ResearchReviewer, Study, require
from thinker.store import graph, read_graph
from . import probe, study, joint_model
from .observations import signals

COMMON = dict(context='C0', origin='Joint acquisition experiment')
CRITERION = 'Justify one physical c17 hypothesis under the fixed model and declared optional internal access.'


def seed(run, **settings):
    contract = joint_model.config(**settings)
    joint_model.checked_problem(contract)  # Validate before writing a run.
    run = Path(run).resolve()
    require(not run.exists() or not any(run.iterdir()), 'Use a fresh run directory')
    _, _, provenance = probe.load()
    contract['source_provenance'] = provenance
    g = graph.init(run, CRITERION, 'Which physical fault can be justified within the acquisition budget?',
                   max_steps=contract['horizon'] + 5)
    src = run/'artifacts/sources'; src.mkdir()
    sources = []
    for rec in provenance['sources']:
        path = src/rec['file']; shutil.copyfile(probe.HERE/'sources'/rec['file'], path)
        require(study.sha(path) == rec['sha256'], 'Source changed during capture')
        sources.append(study.evidence(run, path, 'source-' + rec['file'], 'source'))
    path = run/'artifacts/acquisition-contract.json'; study.write_json(path, contract)
    ev = study.evidence(run, path, 'acquisition-contract-source', 'source'); sources.append(ev)
    nodes = sources + [dict(COMMON, id='acquisition-model', kind='construction', title='Fixed acquisition contract',
        content=json.dumps(contract, sort_keys=True), evidence_ids=[e['id'] for e in sources], acquisition_contract=contract),
        dict(COMMON, id='acquisition-assumptions', kind='assumption', title='Fault, prior, access and cost assumptions',
             content='Healthy or one fixed gate-output stuck at 0/1; exact settled measurements. ' + contract['access'] + ' ' +
                     contract['measurement'] + ' ' + contract['timing'], evidence_ids=[ev['id']])]
    for ident, title, answer in [
        ('Q-physical', 'Which physical hypothesis is justified?', 'A singleton consistent with every obtained observation; extra access remains explicit.'),
        ('Q-acquire', 'Which installations and readings does this policy choose?', 'Retain selected actions, alternatives, expected completion and combined cost under the declared policy.'),
        ('Q-observe', 'What was actually observed and which hypotheses remain?', 'A checked sequence distinguishing capability changes from acquired observations.')]:
        q = graph.question(ident, title, purpose='Connect the answer goal to affordable evidence acquisition.')
        q.update(meaning=title, answer_contract=answer, assumption_ids=['acquisition-assumptions'],
                 expected_insight='Understand what each decision changes and why the final answer is or is not justified.',
                 interest=dict(level='high',reason='This is needed to justify an answer within the declared resource limit.',
                               revisit_when='The answer is established or the model, costs or available access change.'))
        nodes.append(q)
    a = dict(id='setup-acquisition', action='Declare the joint-action study and its subquestions', skill='thinker-insight',
             operation='construct', targets=['Q0'], expected_gain='Make the answer and budget contract reviewable', cost='Authored setup',
             reason='Compare policies without changing the hidden system or the permitted measurements.', evidence_plan='Pinned sources and exact configuration')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[a], selected=a['id'], reason=a['reason']),
        reviews={stage: {r: dict(decision='admit', note='Declared model, hypotheses, costs and access; no diagnosis or successful sensor supplied.')
                        for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Acquisition study initialized.', evidence_ids=[e['id'] for e in sources],
                       skill_use=graph.skill_receipt(g, a['skill'], a['operation'])), add_nodes=nodes,
        update_questions=[dict(id='Q0', reason='Separate physical identification from planning and recorded observations.',
            changes=dict(interest=dict(level='high',reason='The stated physical diagnosis goal remains unresolved.',
                                       revisit_when='Evidence identifies the fault or establishes a scoped limit.'),
                         composition=dict(mode='custom', children=['Q-physical','Q-acquire','Q-observe'],
                         rule='Only a justified physical singleton achieves the goal; the other questions explain the procedure and scope.')))])
    graph.apply(run, packet)
    return run


class Adapter:
    def __init__(self, run, shared=None):
        self.run = Path(run).resolve()
        self.config = self.one(read_graph(run), 'acquisition_contract')
        require(self.config is not None, 'Missing acquisition contract')
        src = self.run/'artifacts/sources'
        for r in self.config['source_provenance']['sources']:
            require(study.sha(src/r['file']) == r['sha256'], 'Changed source')
        self.bench = probe.parse_bench((src/'c17.bench').read_text())
        self.reference = probe.parse_verilog((src/'c17.v').read_text())
        self.problem = joint_model.problem(self.bench, self.reference, self.config, use_reference=True)
        self.solver = joint_model.policy(self.problem, self.config['policy'])
        if shared is not None:
            p, solver = shared
            require(p.baseline == self.problem.baseline and p.sensors == self.problem.sensors
                    and p.prior == self.problem.prior and p.budget == self.problem.budget
                    and p.reading_cost == self.problem.reading_cost, 'Incompatible shared calculation')
            require(type(solver) is type(self.solver), 'Wrong shared policy')
            self.problem, self.solver = p, solver
        self.planner = None

    @staticmethod
    def one(g, key):
        rows = [n[key] for n in g['nodes'] if key in n]
        require(len(rows) <= 1, 'Duplicate acquisition record: ' + key)
        return rows[0] if rows else None

    def step_record(self, state, index, action, output):
        require(index < self.config['horizon'], 'Action horizon exhausted')
        nxt = self.problem.transition(state, action, output)
        return dict(step=index, action=action, output=output, before=state_record(state), after=state_record(nxt),
                    cost=str(self.problem.actions(state)[action].cost), is_observation=not action.startswith('install:'))

    def state(self, g):
        require(self.one(g, 'acquisition_contract') == self.config, 'Changed acquisition contract')
        rows = sorted([n['acquisition_step'] for n in g['nodes'] if 'acquisition_step' in n], key=lambda r: r['step'])
        state = self.problem.initial
        for i, r in enumerate(rows):
            expected = self.step_record(state, i, r['action'], r['output'])
            require(r == expected, 'Invalid action history, budget, posterior or installation')
            state = self.problem.transition(state, r['action'], r['output'])
        final = self.one(g, 'acquisition_report')
        if final:
            require(final['state'] == state_record(state) and final['actions'] == len(rows), 'Stale final report')
        return state, rows, final

    def acquisition_context(self, g):
        state, rows, _ = self.state(g)
        return self.problem, self.solver, state, self.config['horizon'] - len(rows)

    def snapshot(self, g):
        state, rows, report = self.state(g)
        facts = (Fact('physical', {'answer': CRITERION}, positive=('acquisition-final',) if report and report['physical_unique'] else ()),)
        operations = []
        if report is None:
            for action, details in sorted(self.problem.actions(state).items()):
                install = action.startswith('install:')
                operations.append(Operation(action, action, 'thinker-assumptions' if install else 'thinker-insight',
                    'inspect_context' if install else 'experiment', ('Q-acquire' if install else 'Q-observe',), 'acquisition',
                    dict(state=state_record(state), step=len(rows)), (), (), ('physical',), 'check', int(details.cost),
                    'Enable a persistent capability without changing belief.' if install else 'Filter hypotheses using an obtained observation.',
                    'Check reference predictions, one-time installation charge, history, remaining budget and policy selection.',
                    dict(progress='Checked action and exact state update', tool_failure='No supported action result')))
            operations.append(Operation('report', 'Report the supported physical answer and stopping reason',
                'thinker-establish-answer','establish',('Q-physical','Q-acquire','Q-observe'),'acquisition',
                dict(state=state_record(state), step=len(rows)), (), ('physical',), ('physical',), 'derive', 0,
                'Separate a justified singleton from a limited unresolved answer.',
                'Recheck the policy stopping decision and all obtained observations.',
                dict(progress='Scoped physical answer or unresolved limit', tool_failure='No supported conclusion')))
        return Study('c17-acquisition-v1', CRITERION, ((Literal('physical'),),), facts, tuple(operations))

    def report(self, view):
        state, rows, old = self.state(view.graph)
        require(old is None, 'Already reported')
        decision = self.planner.decision(view)
        require(decision['action'] is None, 'Report cannot replace a selected acquisition action')
        unique = len(state.candidates) == 1
        primary_same = len({self.problem.signatures[h] for h in state.candidates}) == 1
        return dict(state=state_record(state), actions=len(rows), physical_unique=unique,
                    primary_outputs_indistinguishable=primary_same and not unique,
                    category=('unique_with_probes' if state.installed else 'unique_outputs') if unique else decision['cause'],
                    spent=str(self.problem.budget - state.budget),
                    installations=sum(not r['is_observation'] for r in rows), readings=sum(r['is_observation'] for r in rows),
                    decision=decision, conditional_access=self.config['access'] if state.installed else None)

    def result(self, op, value, decision, ev):
        index = op.inputs['step']
        premises = ['acquisition-model','acquisition-assumptions'] + ['acquisition-step-%d' % i for i in range(index)]
        if op.id == 'report':
            node = dict(COMMON, id='acquisition-final', kind='claim', title='Acquisition result: ' + value['category'],
                        status='derived', content=json.dumps(value, sort_keys=True), evidence_ids=[ev['id']], acquisition_report=value)
            status = ('answered_conditionally' if value['conditional_access'] else 'answered') if value['physical_unique'] else 'partial'
            updates = [dict(id=q, reason='Checked policy report and retained observation chain.',
                            changes=dict(answer_status=status if q in ('Q0','Q-physical') else 'answered',
                                         answer_ids=[node['id']])) for q in ('Q0','Q-physical','Q-acquire','Q-observe')]
            inf = dict(id='acquisition-final-inference', premise_mode='all', premises=premises, conclusions=[node['id']],
                       evidence_ids=[ev['id']], rule='A physical answer requires exactly one hypothesis consistent with the complete observation history; capability changes supply no observations.')
            return Result('progress', node['title'], dict(add_nodes=[ev,node], add_inferences=[inf], update_questions=updates), [ev['id']])
        node = dict(COMMON, id='acquisition-step-%d' % index, kind='construction', title=op.id + ' -> ' + value['output'],
                    content='Remaining: ' + ', '.join(value['after']['candidates']) + '; remaining budget ' + value['after']['budget'],
                    evidence_ids=[ev['id']], acquisition_step=value)
        choice = dict(COMMON, id='acquisition-choice-%d' % index, kind='claim', title='Policy choice before action %d' % index,
                      content=json.dumps(decision, sort_keys=True), status='derived', evidence_ids=[ev['id']])
        inference = dict(id='acquisition-choice-proof-%d' % index, premise_mode='all', premises=premises,
                         conclusions=[choice['id']], evidence_ids=[ev['id']],
                         rule='Evaluate the declared finite acquisition policy from the public belief and resource state, before obtaining the result.')
        relations = [dict(id='acquisition-prev-%d' % index, source=node['id'], type='depends_on',
                         target='acquisition-step-%d' % (index-1) if index else 'acquisition-model', reason='Preserve complete state and observation history.'),
                     dict(id='acquisition-choice-link-%d' % index, source=node['id'], type='depends_on', target=choice['id'], reason='Action follows the recorded policy choice.'),
                     dict(id='acquisition-purpose-%d' % index, source=node['id'], type='serves',
                          target='Q-acquire' if op.id.startswith('install:') else 'Q-observe', reason='Distinguish capability changes from observations.')]
        return Result('progress', node['title'], dict(add_nodes=[ev,node,choice],add_inferences=[inference],add_relations=relations),[ev['id']])

    def validate(self, view, op, result):
        state, rows, old = self.state(view.graph)
        require(old is None and op in self.snapshot(view.graph).operations, 'Stale acquisition operation')
        evs = [n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence']
        require(len(evs)==1, 'Need one checked action artifact')
        ev=evs[0]; path=(self.run/ev['artifact']['path']).resolve()
        require(path.is_relative_to(self.run) and path.is_file() and study.sha(path)==ev['artifact']['sha256'], 'Invalid evidence artifact')
        actual=json.loads(path.read_text()); decision=self.planner.decision(view)
        require(op.id == (decision['action'] or 'report'), 'Operation differs from selected policy action')
        value=self.report(view) if op.id=='report' else self.step_record(state,len(rows),op.id,actual['value']['output'])
        expected_ev=study.evidence(self.run,path,'acquisition-evidence-%d' % len(rows),
                                   'experiment' if op.id.startswith(('test:','probe:')) else 'derivation')
        require(actual==dict(decision=decision,value=value) and result==self.result(op,value,decision,expected_ev),
                'Unsupported acquisition evidence or graph change')

    def registry(self, device):
        registry=Registry()
        def execute(view,op,skill,workspace):
            state,rows,_=self.state(view.graph); decision=self.planner.decision(view)
            if op.id=='report':value=self.report(view)
            else:
                if op.id.startswith('install:'):output='installed'
                else:
                    vector=tuple(map(int,op.id.split(':',1)[1]))
                    vals=signals(device.circuit,vector,device.fault)
                    output=(''.join(str(vals[w]) for w in self.bench[1]) if op.id.startswith('test:')
                            else json.dumps([vals[w] for w in state.installed],separators=(',',':')))
                value=self.step_record(state,len(rows),op.id,output)
            path=workspace/'acquisition.json'; study.write_json(path,dict(decision=decision,value=value))
            ev=study.evidence(self.run,path,'acquisition-evidence-%d' % len(rows),
                              'experiment' if op.id.startswith(('test:','probe:')) else 'derivation')
            return self.result(op,value,decision,ev)
        registry.register('acquisition',Handler((('thinker-assumptions','inspect_context'),('thinker-insight','experiment'),
                                                ('thinker-establish-answer','establish')),execute,self.validate))
        return registry


def execute(run, actual='healthy', shared=None):
    adapter=Adapter(run,shared=shared)
    require(actual in adapter.problem.hypotheses,'Unknown physical case')
    planner=AcquisitionResearchPlanner(adapter,adapter.registry(study.Circuit(adapter.bench,actual)))
    adapter.planner=planner
    engine=Engine(run,planner,ResearchExecutor(planner),ResearchReviewer(planner),completion_criteria=CRITERION,
                  limits=Limits(max_attempts=adapter.config['horizon']+4,max_result_revisions=0,max_unproductive_attempts=3))
    initial=adapter.solver.decide(adapter.problem.initial,adapter.config['horizon'])
    outcome=engine.run()
    state,rows,report=adapter.state(read_graph(run))
    summary=dict(engine=outcome,policy=adapter.config['policy'],actual_hypothesis=actual,
                 physical_unique=bool(report and report['physical_unique']),remaining=list(state.candidates),
                 truth_retained=actual in state.candidates,actions=[r['action'] for r in rows],
                 spent=str(adapter.problem.budget-state.budget),installed=list(state.installed),
                 readings=sum(r['is_observation'] for r in rows),installations=sum(not r['is_observation'] for r in rows),
                 expected_completion=str(initial.probability),expected_cost=str(initial.cost),
                 category=report['category'] if report else 'no_report',
                 scope='Exact finite simulator contract; not physical hardware, general interestingness or a Lean proof.')
    study.write_json(Path(run)/'summary.json',summary)
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--fault',default='10/sa0')
    parser.add_argument('--policy',choices=('joint','staged'),default='joint')
    parser.add_argument('--budget',type=int,default=5)
    parser.add_argument('--horizon',type=int,default=5)
    args=parser.parse_args()
    print(json.dumps(execute(seed(args.out,policy=args.policy,budget=args.budget,horizon=args.horizon),args.fault),indent=2))


if __name__=='__main__':main()
