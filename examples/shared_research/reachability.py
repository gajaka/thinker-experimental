"""A new domain using the SAME obligation adapter and shared research kernel.

The executor searches; the independent validator checks a concrete path or a
closed separating set. Neither chooses a research action or decides completion.
"""
from collections import deque
import hashlib
import json

from thinker.obligations import Finding, Method
from thinker.research import require
from thinker.research_adapters import ObligationAdapter
from thinker.store import graph


def model(procedure, g):
    p = procedure['spec']['predicate']
    claim = next(n for n in g['nodes'] if n['id'] == procedure['claim'])
    require(p == claim['predicate'], 'Wrong graph problem')
    vertices = p['vertices']
    require(len(set(vertices)) == len(vertices) and vertices, 'Invalid vertices')
    require(p['start'] in vertices and p['target'] in vertices, 'Missing endpoint')
    require(all(len(e) == 2 and set(e) <= set(vertices) for e in p['edges']), 'Invalid edge')
    return p


def search(procedure, g):
    p = model(procedure, g)
    queue = deque([[p['start']]])
    seen = {p['start']}
    budget = procedure['spec']['limit']
    require(type(budget) is int and budget > 0, 'Invalid search budget')
    expanded = 0
    while queue and expanded < budget:
        path = queue.popleft()
        if path[-1] == p['target']:
            return Finding('established', {'path': path})
        expanded += 1
        for a, b in p['edges']:
            if a == path[-1] and b not in seen:
                seen.add(b)
                queue.append(path + [b])
    if queue:
        return Finding('inconclusive', {'expanded': expanded})
    return Finding('refuted', {'closed_set': sorted(seen)})


def verify(procedure, g, finding):
    """Does not rerun BFS or trust the executor's exploration count as a proof."""
    try:
        p = model(procedure, g)
        if finding.verdict == 'established':
            path = finding.payload['path']
            return bool(path) and path[0] == p['start'] and path[-1] == p['target'] and all(
                [a, b] in p['edges'] for a, b in zip(path, path[1:]))
        if finding.verdict == 'refuted':
            closed = set(finding.payload['closed_set'])
            return closed <= set(p['vertices']) and p['start'] in closed and p['target'] not in closed and all(
                b in closed for a, b in p['edges'] if a in closed)
        return finding.verdict == 'inconclusive' and type(finding.payload.get('expanded')) is int and finding.payload['expanded'] >= 0
    except (KeyError, TypeError, ValueError):
        return False


def adapter(run):
    return ObligationAdapter(run, {'graph-path-v1': Method(search, verify)})


def seed(run, reachable=True):
    g = graph.init(run, 'Determine whether the target is reachable in the specified finite graph.',
                   'Is there a directed path from s to t?', max_steps=10)
    p = dict(kind='directed-reachability', vertices=['s', 'a', 'b', 't'], start='s', target='t',
             edges=[['s', 'a'], ['a', 'b'], ['b', 't']] if reachable else [['s', 'a'], ['a', 'b'], ['b', 'a']])
    common = dict(context='C0', origin='Authored finite graph input')
    question = graph.question('QR', 'Is t reachable from s?', purpose='Resolve this exact finite graph.')
    question.update(meaning='A finite directed path exists from s to t in the supplied edge set.',
                    answer_contract='A checked path or a closed set containing s and excluding t.')
    catalog = dict(version=1, target='R', questions={'R': 'QR'}, givens=[], rules=[], procedures=[
        dict(id='short-search', claim='R', requires=[], cost=1, method='graph-path-v1', spec=dict(predicate=p, limit=1)),
        dict(id='full-search', claim='R', requires=[], cost=4, method='graph-path-v1', spec=dict(predicate=p, limit=10))])
    path = run / 'artifacts' / 'graph-input.json'
    path.write_text(json.dumps(p, indent=2) + '\n')
    evidence = dict(common, id='graph-input', kind='evidence', title='Exact finite graph input',
        content='Vertices and directed edges; no future answer or action sequence.', evidence_kind='source',
        locator='graph-input.json', artifact=dict(path=str(path.relative_to(run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    nodes = [question, evidence,
        dict(common, id='R', kind='claim', title='Directed reachability', content=question['meaning'],
             status='candidate', evidence_ids=[], predicate=p),
        dict(common, id='obligations', kind='construction', title='Graph research contract',
             content='Two bounded searches with independently checked evidence.', obligation_catalog=catalog)]
    action = dict(id='setup', action='Record finite graph and checker contracts', skill='thinker-insight',
        operation='construct', targets=['Q0'], expected_gain='Make the exact question executable', cost='Prepared input',
        reason='Separate problem definition from subsequent engine decisions', evidence_plan='Retain exact graph input')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected='setup', reason=action['reason']),
        reviews={stage: {r: dict(decision='admit', note='Authored setup: exact finite graph, no asserted answer.')
                        for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Recorded graph input and contracts.', evidence_ids=['graph-input'],
                       skill_use=graph.skill_receipt(g, 'thinker-insight', 'construct')),
        add_nodes=nodes, update_questions=[dict(id='Q0', reason='Scope the finite reachability question.',
            changes=dict(composition=dict(mode='custom', children=['QR'], rule='Resolve the explicitly defined finite graph only.')))])
    graph.apply(run, packet)
    return run
