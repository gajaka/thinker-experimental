"""Bounded divergence from a checked equality counterexample.

Three authored relation templates are considered. A fixed integer-order
transfer schema licenses one of them; the witness only motivates or rejects
a candidate, never proves it universally. This is not unrestricted invention.
The original Engine owns skill loading, all reviews and journal admission.
"""
import copy
from dataclasses import asdict
import hashlib
import json

from .contracts import Plan, Result, Review, Stop
from .obligations import (Finding, Knowledge, ObligationError, ObligationExecutor,
                          ObligationPlanner, ObligationReviewer, Method,
                          fingerprint, require)
from .store import graph as protocol


SCHEMA = 'integer-order-weakening-v1'
ARGUMENT = ('For every index i in the unchanged domain, A[i] >= 0 and '
            'B[i] >= A[i] imply B[i] >= 0 by transitivity of integer order. '
            'Pointwise equality implies this order relation. A single unequal '
            'pair does not establish the order relation on the entire domain.')


def integer_table(xs):
    return isinstance(xs, list) and bool(xs) and all(type(x) is int for x in xs)


def order_rows(predicate):
    require(set(predicate) == {'kind', 'left', 'right'} and predicate['kind'] == 'right_ge_left',
            'Unsupported generated predicate')
    a, b = predicate['left'], predicate['right']
    require(integer_table(a) and integer_table(b) and len(a) == len(b), 'Invalid integer domain')
    return [y >= x for x, y in zip(a, b)]


def bound_order(procedure, g):
    n = next(n for n in g['nodes'] if n['id'] == procedure['claim'])
    require(procedure['spec']['predicate'] == n['predicate'], 'Checker has another predicate')
    return order_rows(n['predicate'])


def check_order(procedure, g):
    rows = bound_order(procedure, g)
    limit = procedure['spec'].get('limit', len(rows))
    require(type(limit) is int and limit >= 0, 'Invalid check bound')
    count = min(limit, len(rows))
    for i in range(count):
        if not rows[i]:
            return Finding('refuted', {'witness_index': i})
    if count < len(rows):
        return Finding('inconclusive', {'checked_prefix': count})
    return Finding('established', {'checked_indices': list(range(len(rows)))})


def verify_order(procedure, g, finding):
    try:
        rows = bound_order(procedure, g)
        if finding.verdict == 'refuted':
            i = finding.payload.get('witness_index')
            return type(i) is int and 0 <= i < len(rows) and not rows[i]
        if finding.verdict == 'established':
            return finding.payload == {'checked_indices': list(range(len(rows)))} and all(rows)
        if finding.verdict == 'inconclusive':
            n = finding.payload.get('checked_prefix')
            return type(n) is int and 0 <= n < len(rows) and all(rows[:n])
    except (ObligationError, KeyError, TypeError, StopIteration):
        return False
    return False


ORDER_METHOD = Method(check_order, verify_order)


def read_artifact(run, evidence):
    path = (run / evidence['artifact']['path']).resolve()
    require(path.is_relative_to(run.resolve()), 'Evidence escapes run')
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == evidence['artifact']['sha256'], 'Evidence hash mismatch')
    return json.loads(data), path


def trigger_for(k, run):
    """Bind syntax and recheck only the recorded counterexample, not all B values."""
    target = k.nodes[k.target].get('predicate', {})
    if target.get('kind') != 'nonnegative' or not integer_table(target.get('values')):
        return None
    for rule in sorted(k.rules.values(), key=lambda r: r['id']):
        if rule['conclusion'] != k.target or len(rule['premises']) != 2:
            continue
        for h in rule['premises']:
            a = next(p for p in rule['premises'] if p != h)
            eq = k.nodes[h].get('predicate', {})
            nonneg = k.nodes[a].get('predicate', {})
            if (k.status(h) != 'refuted' or k.status(a) != 'established'
                    or set(eq) != {'kind', 'left', 'right'} or eq['kind'] != 'equal'
                    or nonneg != {'kind': 'nonnegative', 'values': eq['left']}
                    or eq['right'] != target['values']):
                continue
            require(integer_table(eq['left']) and len(eq['left']) == len(eq['right']), 'Mismatched domain')
            for support in sorted(k.supports[h]['refuted']):
                node = k.nodes[support]
                receipt = node.get('obligation_result', {})
                if receipt.get('via', {}).get('kind') != 'check':
                    continue
                evidence = [k.nodes[x] for x in node['evidence_ids']]
                require(len(evidence) == 1, 'Ambiguous counterexample evidence')
                record, _ = read_artifact(run, evidence[0])
                action, finding = record['action'], record['finding']
                require(action['catalog'] == k.catalog_id and action['catalog_hash'] == k.hash
                        and action['claim'] == h and action['kind'] == 'check'
                        and action['ref'] == receipt['via']['id'], 'Counterexample action mismatch')
                procedure = k.procedures[action['ref']]
                require(procedure['spec']['predicate'] == eq, 'Counterexample checks another predicate')
                i = finding['payload'].get('witness_index')
                require(finding['verdict'] == 'refuted' and type(i) is int
                        and 0 <= i < len(eq['left']) and eq['left'][i] != eq['right'][i],
                        'Not a valid equality counterexample')
                return dict(source_catalog=k.catalog_id, catalog_hash=k.hash,
                            source_rule=rule['id'], old_claim=h, known_claim=a, target=k.target,
                            known_support=k.proof(a), trigger_support=support,
                            trigger_evidence=evidence[0]['id'], witness_index=i,
                            left=copy.deepcopy(eq['left']), right=copy.deepcopy(eq['right']),
                            context=k.context)
    return None


def diverge(basis):
    """Separate witness consistency from a target-preserving transfer argument."""
    i = basis['witness_index']; a, b = basis['left'][i], basis['right'][i]
    return [
        dict(template='right_ge_left', question='Is B(i) >= A(i) for every index?',
             witness_consistent=b >= a, transfer_supported=True,
             obligation='Check the order relation at every index in the original domain.',
             relevance='Together with known nonnegativity of A, transfers the unchanged target.',
             reason='Eligible for checking; the witness is not a universal proof.' if b >= a
                    else 'The recorded witness already violates this candidate.'),
        dict(template='right_le_left', question='Is B(i) <= A(i) for every index?',
             witness_consistent=b <= a, transfer_supported=False,
             obligation='A different transfer argument or extra premises would be required.',
             relevance='An upper bound by nonnegative A does not give a lower bound for B.',
             reason='Insufficient by itself: A=0, B=-1 satisfies this relation and refutes the target.'),
        dict(template='unequal', question='Are A and B unequal as functions?',
             witness_consistent=a != b, transfer_supported=False,
             obligation='A different transfer argument or extra premises would be required.',
             relevance='Inequality alone does not transfer nonnegativity.',
             reason='Already witnessed; A=0, B=-1 shows why it does not suffice for the target.')]


class GrowthPolicy:
    """One bounded divergence/convergence episode per immutable root catalog."""
    def __init__(self, root_catalog, run, *, check_limit=None):
        require(check_limit is None or type(check_limit) is int and check_limit >= 0, 'Invalid check limit')
        self.root, self.run, self.check_limit = root_catalog, run.resolve(), check_limit

    def state(self, g):
        root = Knowledge(g, self.root)
        markers = [n for n in g['nodes'] if n.get('question_growth', {}).get('root') == self.root]
        require(len(markers) <= 1, 'Expansion budget exceeded or ambiguous successor')
        if not markers:
            return root, False
        marker = markers[0]
        record, path = read_artifact(self.run, root.nodes[marker['evidence_ids'][0]])
        # Reconstruct the exact admission from the immutable predecessor.
        basis = trigger_for(root, self.run)
        require(basis is not None, 'Expansion has no valid trigger')
        expected = self.result(g, basis, path)
        require(record == self.record(root, basis), 'Expansion record/configuration changed')
        for n in expected.delta['add_nodes']:
            actual = root.nodes.get(n['id'])
            require(actual is not None, 'Missing expansion record')
            # Questions may subsequently receive answers, but not new meanings.
            fields = set(n) - ({'answer_status', 'answer_ids', 'work_status', 'interest', 'composition'}
                               if n['kind'] == 'question' else set())
            require(all(actual.get(key) == n[key] for key in fields), 'Changed expansion meaning or contract')
        return Knowledge(g, marker['question_growth']['successor']) if marker['question_growth']['successor'] else root, True

    def record(self, k, basis):
        candidates = diverge(basis)
        eligible = [x['template'] for x in candidates if x['witness_consistent'] and x['transfer_supported']]
        return dict(schema=SCHEMA, basis=basis, candidates=candidates, selected=eligible[0] if eligible else None,
                    expansion_budget=1, check_limit=self.check_limit, reference_argument=ARGUMENT,
                    rule_scope='Exact integers, same full finite index domain, unchanged target.',
                    necessity='No general necessity verdict follows from this proposal. It tests a sufficient condition.')

    def decide(self, view):
        k, explored = self.state(view.graph)
        ordinary = ObligationPlanner(k.catalog_id).decide(view)
        if explored or view.feedback or k.conflicts or k.status(k.target) != 'open':
            return ordinary
        basis = trigger_for(k, self.run)
        if basis is None:
            return ordinary
        action = dict(id='explore:' + fingerprint(basis)[:16],
            action='Generate and assess weaker relations from the equality counterexample',
            skill='thinker-question-explore', operation='open_from_insight', targets=[basis['trigger_support']],
            expected_gain='Find a target-relevant weaker bridge, or record why no template qualifies.',
            cost='One bounded exploration; at most three relation templates and one new checked route.',
            reason='Inspect the failed sufficient condition once before falling back to an existing direct check.',
            evidence_plan='Retain the witness, all proposed relations, rejection reasons and unchanged goal bindings.',
            growth_action=dict(schema=SCHEMA, root=self.root, basis=basis, check_limit=self.check_limit),
            riders=dict(question=k.questions[k.target], assumptions={'known':basis['known_support']},
                insight={'candidate':'Open an unproved question; do not infer its answer.',
                         'none':'Record the exhausted template set and return to existing routes.'},
                justification='Recheck the trigger, instantiate the fixed order schema and retain all alternatives.'))
        alternatives = ordinary.candidates if isinstance(ordinary, Plan) else []
        return Plan([action]+alternatives, action['id'],
                    'Spend the single declared exploration episode on the failed bridge; then converge on a '
                    'witness-consistent, target-relevant candidate or resume existing routes. This is not an optimality claim.')

    def result(self, g, basis, artifact):
        artifact = artifact.resolve()
        require(artifact.is_relative_to(self.run), 'Expansion evidence escapes run')
        k = Knowledge(g, self.root); record = self.record(k, basis)
        suffix = fingerprint(dict(basis=basis, schema=SCHEMA, check_limit=self.check_limit))[:16]
        eid, mid = 'GE-'+suffix, 'GA-'+suffix
        cid, qid, rid, kid = 'GC-'+suffix, 'GQ-'+suffix, 'GR-'+suffix, 'GK-'+suffix
        selected = record['selected']
        common = dict(context=k.context, origin='Bounded counterexample-driven relation generation')
        evidence = dict(common, id=eid, kind='evidence', title='Divergence and convergence record',
            content='Three authored templates, exact trigger and selection reasons; no universal candidate answer.',
            evidence_kind='derivation', locator='question-growth.json',
            artifact=dict(path=str(artifact.relative_to(self.run)), sha256=hashlib.sha256(artifact.read_bytes()).hexdigest()))
        marker = dict(common, id=mid, kind='construction', title='One bounded exploration completed',
            content='Candidates and reasons are retained; the root catalog, target and previous refutation are unchanged.',
            evidence_ids=[eid], question_growth=dict(root=self.root, root_hash=k.hash, successor=kid if selected else None))
        nodes, relations, inferences, updates = [evidence, marker], [], [], []
        relations.append(dict(id='GL-source-'+suffix, source=mid, target=eid, type='has_source', reason='Inspect every candidate and its disposition.'))
        if selected:
            predicate = dict(kind=selected, left=basis['left'], right=basis['right'])
            claim = dict(common, id=cid, kind='claim', title='B is pointwise at least A',
                content='For every index in the original domain, B[i] >= A[i].', status='candidate', evidence_ids=[], predicate=predicate)
            q = protocol.question(qid, 'Is B everywhere at least A?', purpose='Establish the original nonnegativity target without requiring equality.')
            q.update(context=k.context, origin=common['origin'], meaning=claim['content'],
                answer_contract='A complete check on the unchanged finite domain, or a valid violating index.',
                expected_insight='A positive answer enables order transfer. A negative answer blocks only this new route.',
                interest=dict(level='high', reason='A sufficient route to the unchanged target; the trigger does not yet refute it.',
                              revisit_when='The candidate is checked, the goal changes, or other evidence becomes available.'))
            rule = dict(common, id=rid, kind='claim', title='Integer order transfers nonnegativity',
                content=ARGUMENT, status='derived', evidence_ids=[eid])
            c = copy.deepcopy(k.catalog)
            c['questions'][cid] = qid
            c['givens'] = [dict(claim=claim_id, verdict=verdict, support=support)
                           for claim_id, sides in sorted(k.supports.items()) for verdict, supports in sorted(sides.items())
                           for support in sorted(supports)]
            c['rules'].append(dict(id='order-transfer-'+suffix, premises=[basis['known_claim'],cid], conclusion=k.target, support=rid))
            c['procedures'] = [p for p in c['procedures'] if p['id'] not in k.attempted and k.status(p['claim']) == 'open']
            spec = dict(predicate=predicate)
            if self.check_limit is not None: spec['limit'] = self.check_limit
            c['procedures'].append(dict(id='check-order-'+suffix, claim=cid, requires=[], cost=1,
                                        method='finite-order-v1', spec=spec))
            catalog = dict(common, id=kid, kind='construction', title='Extended immutable obligation catalog',
                content='Same target and context; original support is retained with one additional unproved route.', obligation_catalog=c)
            nodes.extend([claim,q,rule,catalog])
            relations.extend([
                dict(id='GL-open-'+suffix, source=basis['trigger_support'], target=qid, type='opens', reason='The witness motivates this question; it does not entail its answer.'),
                dict(id='GL-old-'+suffix, source=qid, target=k.questions[basis['old_claim']], type='derived_from', reason='Weaken the sufficient premise while retaining its negative answer.'),
                dict(id='GL-goal-'+suffix, source=qid, target=g['goal_id'], type='serves', reason='The original target and domain are unchanged.'),
                dict(id='GL-history-'+suffix, source=kid, target=k.catalog_id, type='derived_from', reason='Versioned extension; no predecessor edit or deletion.')])
            inferences.append(dict(id='GI-schema-'+suffix, premise_mode='all', premises=[k.catalog_id], conclusions=[rid],
                                   evidence_ids=[eid], rule='Instantiate the fixed integer-order schema on the exact bound tables. '+ARGUMENT))
            parent = k.nodes[k.questions[k.target]]
            composition = copy.deepcopy(parent['composition'])
            composition.update(mode='custom', children=list(dict.fromkeys(composition['children']+[qid])),
                rule='Alternative sufficient routes: original equality transfer, known nonnegativity plus the new order relation, or direct checking. A false bridge does not refute the target.')
            updates.append(dict(id=parent['id'], reason='Add an alternative route without changing the target meaning.', changes=dict(composition=composition)))
        summary = 'Opened a new, unproved order question and a versioned route to the unchanged target.' if selected else 'No template qualifies; retain the analysis and resume existing routes.'
        return Result('progress', summary, dict(add_nodes=nodes, add_relations=relations, add_inferences=inferences, update_questions=updates), [eid])


class GrowthExecutor:
    def __init__(self, policy, methods):
        self.policy, self.methods = policy, dict(methods)
        self.methods['finite-order-v1'] = ORDER_METHOD

    def execute(self, view, action, skill, workspace):
        if 'growth_action' not in action:
            k, _ = self.policy.state(view.graph)
            return ObligationExecutor(k.catalog_id, self.methods).execute(view, action, skill, workspace)
        k = Knowledge(view.graph, self.policy.root)
        basis = action['growth_action']['basis']
        artifact = workspace/'question-growth.json'
        artifact.write_text(json.dumps(self.policy.record(k, basis), indent=2, sort_keys=True)+'\n')
        return self.policy.result(view.graph, basis, artifact)

    def revise(self, view, action, skill, result, feedback, workspace):
        return result


class GrowthReviewer:
    def __init__(self, policy, methods):
        self.policy, self.methods = policy, dict(methods)
        self.methods['finite-order-v1'] = ORDER_METHOD

    def assess(self, rider, instructions, context):
        try:
            planned = self.policy.decide(context.view)
            require(context.proposal == asdict(planned), 'Stale or altered growth decision')
            k, _ = self.policy.state(context.view.graph)
            action = next((a for a in planned.candidates if a['id'] == planned.selected), None) if isinstance(planned, Plan) else None
            if action is None or 'growth_action' not in action:
                return ObligationReviewer(k.catalog_id, self.methods, self.policy.run).assess(rider, instructions, context)
            require(rider in {'question','assumptions','insight','justification'}, 'Unknown Rider')
            require(context.skill is not None and context.skill.name == action['skill']
                    and context.skill.operation == action['operation'], 'Wrong exploration skill')
            if context.stage == 'after':
                require(isinstance(context.result, Result), 'Missing growth result')
                evidences = [n for n in context.result.delta.get('add_nodes',[]) if n['kind']=='evidence']
                require(len(evidences)==1, 'Missing/extra exploration evidence')
                record, path = read_artifact(self.policy.run, evidences[0])
                require(record == self.policy.record(k, action['growth_action']['basis']), 'Altered candidate assessment')
                expected = self.policy.result(context.view.graph, action['growth_action']['basis'], path)
                require(context.result == expected, 'Expansion changes the goal, claims an answer, or exceeds its contract')
            else:
                require(context.stage == 'before', 'Unsupported growth review stage')
            notes = dict(question='One weaker candidate has its own exact answer contract; necessity and sufficiency remain distinct.',
                assumptions='Exact integer bindings, original domain, target and known premise retained; no restriction or new assumed truth.',
                insight='Three templates assessed; one bounded episode, explicit dispositions, no universal conclusion from a witness.',
                justification='Trigger independently rechecked; fixed order-transfer argument instantiated; proposed question remains unproved.')
            return Review('admit', notes[rider])
        except (ObligationError, KeyError, TypeError, ValueError, OSError) as exc:
            return Review('revise', str(exc))
