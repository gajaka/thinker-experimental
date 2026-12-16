"""Run the bounded policy on finite functions. This is an authored benchmark.

The initial contracts, reference theorem, checkers and costs are supplied.
The Engine chooses the path from results; no completed answer graph is given.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker import Engine, Limits
from thinker.obligations import (Finding, Knowledge, Method, ObligationExecutor,
                                  ObligationPlanner, ObligationReviewer)
from thinker.store import graph, read_graph


def truth_rows(predicate):
    """Exact integers on an explicitly finite, nonempty domain of indices."""
    if predicate['kind'] == 'nonnegative':
        values = predicate['values']
        if not values or not all(type(x) is int for x in values):
            raise ValueError('Nonempty integer table required')
        return [v >= 0 for v in values]
    if predicate['kind'] == 'equal':
        a, b = predicate['left'], predicate['right']
        if not a or len(a) != len(b) or not all(type(x) is int for x in a + b):
            raise ValueError('Equal-length nonempty integer tables required')
        return [x == y for x, y in zip(a, b)]
    raise ValueError('Unsupported finite predicate')


def bound_predicate(procedure, g):
    claim = next(n for n in g['nodes'] if n['id'] == procedure['claim'])
    if procedure['spec']['predicate'] != claim['predicate']:
        raise ValueError('Procedure is checking a different claim')
    return claim['predicate']


def check_table(procedure, g):
    predicate = bound_predicate(procedure, g)
    rows = truth_rows(predicate)
    limit = procedure['spec'].get('limit', len(rows))
    if type(limit) is not int or limit < 0:
        raise ValueError('Invalid search bound')
    checked = min(limit, len(rows))
    failures = [i for i, ok in enumerate(rows[:checked]) if not ok]
    if failures:
        return Finding('refuted', {'witness_index': failures[0]})
    if checked < len(rows):
        return Finding('inconclusive', {'checked_prefix': checked})
    return Finding('established', {'checked_indices': list(range(len(rows)))})


def verify_table(procedure, g, finding):
    # Validate evidence against the full predicate, not merely the requested
    # search budget. Search failure must never count as a counterexample.
    try:
        predicate = bound_predicate(procedure, g)
        rows = truth_rows(predicate)
        if finding.verdict == 'refuted':
            i = finding.payload.get('witness_index')
            return type(i) is int and 0 <= i < len(rows) and not rows[i]
        if finding.verdict == 'established':
            return finding.payload == {'checked_indices': list(range(len(rows)))} and all(rows)
        if finding.verdict == 'inconclusive':
            n = finding.payload.get('checked_prefix')
            return type(n) is int and 0 <= n < len(rows) and all(rows[:n])
    except (KeyError, TypeError, ValueError):
        return False
    return False


METHODS = {'finite-table-v1': Method(check_table, verify_table)}


def seed(run, scenario='transfer', transform=None):
    """Authored problem setup via graph admission; never edit an existing run."""
    g = graph.init(run, 'Establish nonnegativity of the finite function B.',
                   'Are all values of B nonnegative?', max_steps=12)
    context = 'finite-integers'
    a = [4, 1, 0, 1, 4]
    b = a[:] if scenario in {'transfer', 'inconclusive'} else [4, 1, 1, 1, 4]
    if scenario == 'negative':
        b = [4, 1, -1, 1, 4]
    predicates = {
        'A': dict(kind='nonnegative', values=a),
        'H': dict(kind='equal', left=a, right=b),
        'B': dict(kind='nonnegative', values=b)}
    statements = {'A': 'Every listed value of A is nonnegative.',
                  'H': 'A and B are equal at every listed index.',
                  'B': 'Every listed value of B is nonnegative.'}
    common = dict(context=context, origin='Authored finite obligation-policy evaluation')
    nodes = []
    for name in ('A', 'H', 'B'):
        nodes.append(dict(common, id=name, kind='claim', title=statements[name], content=statements[name],
                          status='candidate', evidence_ids=[], predicate=predicates[name]))
        q = graph.question('Q' + name, 'Does %s hold?' % name, purpose='Establish the scoped target B.')
        q.update(context=context, meaning=statements[name], answer_contract='A complete finite check or a valid violating index.',
                 expected_insight='Resolve this exact obligation; a negative premise only blocks its dependent route.')
        nodes.append(q)
    next(n for n in nodes if n['id'] == 'QB')['composition'] = dict(mode='custom', children=['QA', 'QH'],
        rule='A and H together suffice for B via the supplied theorem. B also admits direct checking; a false H does not refute B.')
    definition = dict(common, id='definitions', kind='construction', title='Finite integer functions',
                      content='Domain is the five indices 0..4. Nonnegative means every listed integer is >= 0. Equality is pointwise.')
    # This short reference argument is an explicit trusted input, not a new Lean proof.
    evidence_payload = dict(domain=list(range(5)), A=predicates['A'], A_check=all(x >= 0 for x in a),
        reference_argument='For each index i, H gives B[i] = A[i]; A[i] >= 0 therefore gives B[i] >= 0. All indices are in the same finite domain.')
    path = run / 'artifacts' / 'input-contracts.json'
    path.write_text(json.dumps(evidence_payload, indent=2) + '\n')
    evidence = dict(common, id='input-evidence', kind='evidence', title='Reviewed input argument and finite observation',
                    content='Reference implication and actual complete check of A; no formal-kernel claim.',
                    evidence_kind='derivation', locator='input-contracts.json',
                    artifact=dict(path=str(path.relative_to(run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    known = dict(common, id='known-A', kind='claim', title='A established', content=statements['A'],
                 status='observed', evidence_ids=['input-evidence'])
    theorem = dict(common, id='transfer-theorem', kind='claim', title='Equality transfers nonnegativity',
                   content='If A is nonnegative and H is pointwise equality, then B is nonnegative.',
                   status='derived', evidence_ids=['input-evidence'])
    catalog = dict(version=1, target='B', questions={x: 'Q' + x for x in predicates},
        givens=[dict(claim='A', verdict='established', support='known-A')],
        rules=[dict(id='transfer', premises=['A', 'H'], conclusion='B', support='transfer-theorem')],
        procedures=[dict(id='check-equality', claim='H', requires=[], cost=1, method='finite-table-v1', spec=dict(predicate=predicates['H'])),
                    dict(id='check-target', claim='B', requires=[], cost=5, method='finite-table-v1', spec=dict(predicate=predicates['B']))])
    if scenario == 'inconclusive':
        catalog['procedures'][0]['spec']['limit'] = 1
    nodes.extend([definition, evidence, known, theorem,
                  dict(common, id='obligations', kind='construction', title='Structured obligation problem',
                       content='Supplied contracts and procedures; no answer for H or B and no preselected path.',
                       obligation_catalog=catalog)])
    packet = graph.packet_template(g)
    candidate = dict(id='setup', action='Record the explicit finite problem and reference argument',
        skill='thinker-insight', operation='construct', targets=['Q0'], expected_gain='Define the bounded policy experiment',
        cost='Prepared input', reason='Keep setup separate from engine decisions', evidence_plan='Retain the input contracts')
    packet.update(decision=dict(candidates=[candidate], selected='setup', reason=candidate['reason']),
        reviews={stage: {r: dict(decision='admit', note='Authored setup review: finite exact integers, explicit theorem argument, no completed H/B answer supplied.')
                         for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Recorded the authored input only.', evidence_ids=['input-evidence'],
                       skill_use=graph.skill_receipt(g, 'thinker-insight', 'construct')),
        add_contexts=[dict(id=context, description='Exact integer function tables on indices 0..4; no real-valued, float32 or arbitrary-input claim.')],
        add_nodes=nodes, add_inferences=[dict(id='input-argument', premise_mode='all', premises=['definitions'],
            conclusions=['transfer-theorem'], evidence_ids=['input-evidence'], rule=evidence_payload['reference_argument'])],
        update_questions=[dict(id='Q0', reason='The exact finite question is recorded as a scoped child.', changes=dict(
            composition=dict(mode='custom', children=['QB'], rule='Use the finite question; no claim about other domains.')))])
    if transform:
        transform(packet)
    graph.apply(run, packet)
    return run


def execute(run, methods=None):
    methods = METHODS if methods is None else methods
    k = Knowledge(read_graph(run), 'obligations')
    engine = Engine(run, ObligationPlanner('obligations'), ObligationExecutor('obligations', methods),
                    ObligationReviewer('obligations', methods, run), completion_criteria=k.criteria,
                    limits=Limits(max_attempts=10, max_result_revisions=0))
    return engine.run()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--scenario', choices=['transfer', 'different', 'negative', 'inconclusive'], default='transfer')
    args = parser.parse_args()
    run = seed(args.out.resolve(), args.scenario)
    report = execute(run)
    state = json.loads((run / 'engine.json').read_text())
    actions = [e['decision']['selected'] for e in state['events'] if e['kind'] == 'selected']
    print(json.dumps(dict(status=report['status'], actions=actions, run=str(run), reason=report['reason']), indent=2))


if __name__ == '__main__':
    main()
