"""Checked interface repair through the existing ResearchPlanner and Engine.

Domain input is a finite table and a feature vocabulary, never an action script.
Lean checks interfaces and proposes witness-screened extensions; the independent
Python validator checks witness membership, complete fibers and proposed effects.
This is bounded construction search, not automatic interpretation of papers.
"""
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import subprocess

from .contracts import Result
from .research import Fact, Literal, Operation, Study, Handler, Registry, require, digest, OUTCOMES
from .store import graph, read_graph

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / 'thinker-lean/.lake/build/bin/thinker_repair'
SCHEMA = 'thinker-interface-study-v1'


def validate_input(data):
    require(set(data) == {'schema', 'name', 'meaning', 'features', 'rows',
                          'seed_columns', 'target_bound'}, 'Invalid study fields')
    require(data['schema'] == SCHEMA, 'Unknown study schema')
    require(all(isinstance(data[k], str) and data[k].strip() for k in ('name', 'meaning')), 'Missing meaning')
    features, rows = data['features'], data['rows']
    require(isinstance(features, list) and 1 <= len(features) <= 8, 'Expected 1..8 features')
    require(all(isinstance(f, dict) and set(f) == {'id', 'cost'}
                and isinstance(f['id'], str) and f['id'] and type(f['cost']) is int
                and f['cost'] > 0 for f in features), 'Invalid feature contract')
    require(len({f['id'] for f in features}) == len(features), 'Duplicate feature ID')
    require(isinstance(rows, list) and 1 <= len(rows) <= 512, 'Expected 1..512 rows')
    for row in rows:
        require(isinstance(row, dict) and set(row) == {'id', 'features', 'target'}, 'Invalid row')
        require(isinstance(row['id'], str) and row['id'], 'Invalid row ID')
        require(isinstance(row['features'], list) and len(row['features']) == len(features), 'Wrong row width')
        require(all(type(x) is int and 0 <= x < 2**32 for x in row['features'] + [row['target']]), 'Invalid exact value')
    require(len({r['id'] for r in rows}) == len(rows), 'Duplicate row ID')
    seeds = data['seed_columns']
    require(isinstance(seeds, list) and seeds, 'Missing initial interface')
    for cols in seeds:
        require(isinstance(cols, list) and all(type(i) is int and 0 <= i < len(features) for i in cols), 'Invalid columns')
        require(cols == sorted(set(cols)), 'Columns must be distinct and canonical')
    require(len({tuple(c) for c in seeds}) == len(seeds), 'Duplicate seed')
    require(type(data['target_bound']) is int and 0 <= data['target_bound'] < 2**32, 'Invalid bound')
    return data


def projection(row, columns):
    return tuple(row['features'][i] for i in columns)


def obstructs(rows, columns, witness):
    require(isinstance(witness, list) and len(witness) == 2, 'Invalid witness pair')
    by_id = {r['id']: r for r in rows}
    require(all(isinstance(i, str) and i in by_id for i in witness), 'Witness outside domain')
    a, b = (by_id[i] for i in witness)
    return projection(a, columns) == projection(b, columns) and a['target'] != b['target']


def decoder(rows, columns):
    """Independent O(n) fiber check; no call to the Lean pairwise algorithm."""
    table = {}
    for row in rows:
        key = projection(row, columns)
        if key in table and table[key] != row['target']:
            return None
        table[key] = row['target']
    return [{'view': list(k), 'target': v} for k, v in sorted(table.items())]


def question_id(columns):
    return 'Q-interface-' + ('-'.join(map(str, columns)) or 'empty')


def question(columns, data):
    names = [data['features'][i]['id'] for i in columns]
    q = graph.question(question_id(columns), 'Does interface ' + repr(names) + ' determine the target?',
                       purpose='Supply a sufficient intermediate interface for the unchanged goal.')
    q.update(meaning='Every two declared rows with this same view have the same target.',
             answer_contract='A complete fiber check, or an in-domain equal-view/different-target witness.',
             expected_insight='Identify whether this interface loses target-relevant information.',
             interface_columns=list(columns), origin='Declared or counterexample-guided candidate; not preanswered')
    return q


def helper_claim(columns):
    return dict(id='H-' + question_id(columns), kind='claim', context='C0',
        origin='Candidate intermediate lemma; not an established premise',
        title='Interface sufficiency lemma for ' + question_id(columns),
        content='For every two rows in this study, equal selected feature values imply equal target values.',
        status='candidate', evidence_ids=[], helper_for=question_id(columns))


def native_request(data, mode, columns=(), witnesses=()):
    return dict(schema='thinker-interface-repair-v1', binding=digest(data), mode=mode,
                width=len(data['features']), rows=data['rows'], columns=list(columns),
                witnesses=list(witnesses), bound=data['target_bound'])


def invoke(request):
    require(BINARY.is_file(), 'Build thinker_repair before running the study')
    result = subprocess.run([str(BINARY)], input=json.dumps(request), text=True,
                            capture_output=True, timeout=30)
    require(result.returncode == 0, 'Native checker failed: ' + result.stdout[:400])
    return json.loads(result.stdout)


def validate_native(data, request, reply):
    require(request == native_request(data, request['mode'], request['columns'], request['witnesses']), 'Changed native contract')
    common = dict(schema='thinker-interface-repair-result-v1', binding=digest(data),
                  mode=request['mode'], columns=request['columns'])
    require(all(reply.get(k) == v for k, v in common.items()), 'Wrong native response binding')
    cols, rows = request['columns'], data['rows']
    if request['mode'] == 'bound':
        require(digest(reply) == digest(dict(common, within_bound=all(r['target'] <= data['target_bound'] for r in rows))), 'Incorrect bound result')
    elif request['mode'] == 'check':
        require(set(reply) == set(common) | {'status', 'sufficient', 'witness', 'witness_valid'}, 'Unexpected check fields')
        good = decoder(rows, cols) is not None
        require(type(reply['sufficient']) is bool and reply['sufficient'] == good, 'Incorrect sufficiency result')
        require(reply['status'] == ('established' if good else 'refuted'), 'Wrong check status')
        if good:
            require(reply['witness'] is None and reply['witness_valid'] is None, 'Positive result carries a contradiction')
        else:
            require(reply['witness_valid'] is True and obstructs(rows, cols, reply['witness']), 'Invalid counterexample')
    else:
        screened = [dict(columns=cols + [i], blocked_by_witness=any(
            obstructs(rows, cols + [i], w) for w in request['witnesses']))
            for i in range(len(data['features'])) if i not in cols]
        candidates = [c['columns'] for c in screened if not c['blocked_by_witness']]
        require(digest(reply) == digest(dict(common, status='unproved_proposals', candidates=candidates,
                              screened=screened)), 'Incorrect candidate screening')


class InterfaceRepairAdapter:
    def __init__(self, run):
        self.run = Path(run).resolve()

    def artifact(self, node):
        path = (self.run / node['artifact']['path']).resolve()
        require(path.is_relative_to(self.run), 'Evidence outside run')
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == node['artifact']['sha256'], 'Changed evidence')
        return json.loads(raw), path

    def state(self, g):
        nodes = {n['id']: n for n in g['nodes']}
        data, _ = self.artifact(nodes['interface-input'])
        validate_input(data)
        require(nodes['interface-study']['input_hash'] == digest(data), 'Changed study identity')
        candidates = sorted((n for n in g['nodes'] if 'interface_columns' in n), key=lambda n: n['id'])
        witnesses = []
        for n in g['nodes']:
            if 'interface_witness' in n:
                w = n['interface_witness']
                require(n['status'] == 'observed' and n['evidence_ids'], 'Unestablished witness')
                require(obstructs(data['rows'], nodes[n['refuted_interface']]['interface_columns'], w), 'Wrong witness scope')
                witnesses.append(w)
        witnesses = sorted({tuple(w) for w in witnesses})
        return data, nodes, candidates, [list(w) for w in witnesses]

    def snapshot(self, g):
        data, nodes, candidates, witnesses = self.state(g)
        criteria = nodes['interface-study']['criteria']
        facts = []
        for q in [nodes['Q-range'], nodes['Q0']] + candidates:
            facts.append(Fact(q['id'], dict(model=digest(data), meaning=q['meaning'],
                columns=q.get('interface_columns')), tuple(q['answer_ids']) if q['answer_status'] == 'answered_yes' else (),
                tuple(q['answer_ids']) if q['answer_status'] == 'answered_no' else ()))
        ops = []
        def operation(ident, mode, targets, requires, resolves, contributes, kind, cost, inputs):
            skill, op = (('thinker-repair-plan', 'revise_interface') if mode == 'propose' else
                         ('thinker-question-structure', 'compose') if mode == 'compose' else
                         ('thinker-justification', 'attempt_proof'))
            ops.append(Operation(ident, mode.title() + ' interface obligation', skill, op, tuple(targets),
                'interface-repair', dict(mode=mode, model=digest(data), **inputs), tuple(requires),
                tuple(resolves), tuple(contributes), kind, cost,
                'Resolve or repair one route while retaining the exact target and independent evidence.',
                'Exact domain-bound evidence; screened proposals remain open until a full check.', OUTCOMES))
        operation('check:range', 'bound', ['Q-range'], [], ['Q-range'], [], 'check', 0, {})
        for q in candidates:
            cols, qid = q['interface_columns'], q['id']
            operation('check:' + qid, 'check', [qid], [Literal('Q-range')], [qid], [], 'check',
                      sum(data['features'][i]['cost'] for i in cols), dict(question=qid, columns=cols))
            operation('compose:' + qid, 'compose', ['Q0'], [Literal('Q-range'), Literal(qid)], ['Q0'], [],
                      'derive', 0, dict(question=qid, columns=cols))
            if q['answer_status'] == 'answered_no' and len(cols) < len(data['features']):
                # One proposal episode per exact obstruction set; no repeated failed search.
                episode = digest(dict(question=qid, witnesses=witnesses))
                if not any(n.get('repair_episode') == episode for n in g['nodes']):
                    operation('repair:' + qid + ':' + episode[:8], 'propose', [qid], [Literal(qid, False)],
                        [], ['Q0'], 'expand', len(cols),
                        dict(question=qid, columns=cols, witnesses=witnesses, episode=episode))
        return Study('interface:' + digest(data), criteria, ((Literal('Q0'),),), tuple(facts), tuple(ops))

    def registry(self):
        registry = Registry()
        registry.register('interface-repair', Handler((('thinker-repair-plan', 'revise_interface'),
            ('thinker-question-structure', 'compose'), ('thinker-justification', 'attempt_proof')),
            self.execute, self.validate))
        return registry

    def execute(self, view, op, skill, workspace):
        data, _, _, _ = self.state(view.graph)
        record = dict(model=digest(data), revision=view.graph['revision'], operation=asdict(op))
        mode = op.inputs['mode']
        if mode == 'compose':
            record['decoder'] = decoder(data['rows'], op.inputs['columns'])
        else:
            request = native_request(data, mode, op.inputs.get('columns', []), op.inputs.get('witnesses', []))
            record.update(request=request, response=invoke(request),
                          executable_sha256=hashlib.sha256(BINARY.read_bytes()).hexdigest())
        record = json.loads(json.dumps(record))
        path = workspace / 'interface-result.json'
        path.write_text(json.dumps(record, indent=2) + '\n')
        return self.result(view.graph, op, record, path)

    def result(self, g, op, record, path):
        path = Path(path).resolve()
        require(path.is_relative_to(self.run), 'Evidence outside run')
        data, nodes, candidates, _ = self.state(g)
        expected_fields = {'model', 'revision', 'operation'} | ({'decoder'} if op.inputs['mode'] == 'compose'
            else {'request', 'response', 'executable_sha256'})
        require(set(record) == expected_fields, 'Unexpected worker report fields')
        require(record['model'] == digest(data) and record['revision'] == g['revision']
                and record['operation'] == json.loads(json.dumps(asdict(op))), 'Stale worker report or changed operation')
        key = digest(record)[:20]
        eid, rid = 'E-interface-' + key, 'R-interface-' + key
        common = dict(context='C0', origin='Executed finite interface investigation')
        evidence = dict(common, id=eid, kind='evidence', title='Checked interface worker report',
            content='Exact input, revision, result and checker binding; no natural-language correctness claim.',
            evidence_kind='checker', locator=path.name,
            artifact=dict(path=str(path.relative_to(self.run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
        added, updates, relations, inferences = [evidence], [], [], []
        mode = op.inputs['mode']
        if mode == 'compose':
            cols = op.inputs['columns']; expected = decoder(data['rows'], cols)
            require(expected is not None and digest(record['decoder']) == digest(expected), 'Invalid complete reconstruction')
            qid = op.inputs['question']
            require(all(nodes[q]['answer_status'] == 'answered_yes' for q in ('Q-range', qid)), 'Unsupported composition')
            added.append(dict(common, id=rid, kind='claim', title='Target reconstructed by checked interface',
                content='The recorded decoder reconstructs every target in the unchanged nonempty domain.',
                status='derived', evidence_ids=[eid]))
            inferences.append(dict(id='J-' + key, premise_mode='all',
                premises=nodes['Q-range']['answer_ids'] + nodes[qid]['answer_ids'], conclusions=[rid],
                evidence_ids=[eid], rule='Complete interface decoder and retained target-bound obligation hold together.'))
            updates.append(dict(id='Q0', reason='Both obligations checked for the same unchanged model.',
                changes=dict(answer_status='answered_yes', answer_ids=[rid])))
            outcome = 'progress'
        else:
            validate_native(data, record['request'], record['response'])
            require(record['request'] == native_request(data, mode, op.inputs.get('columns', []),
                    op.inputs.get('witnesses', [])), 'Wrong worker request')
            require(record['executable_sha256'] == hashlib.sha256(BINARY.read_bytes()).hexdigest(), 'Changed checker executable')
            reply = record['response']
            if mode == 'propose':
                newcols = sorted({tuple(sorted(c)) for c in reply['candidates']} -
                                 {tuple(q['interface_columns']) for q in candidates})
                for cols in newcols:
                    new = question(cols, data); added.extend([new, helper_claim(cols)])
                    relations.append(dict(id='opens-' + key + '-' + new['id'], source=op.inputs['question'],
                        type='opens', target=new['id'], reason='Checked information loss motivates this unproved extension.'))
                added.append(dict(common, id=rid, kind='construction', title='Interface repair proposals',
                    content='Witness-screened alternatives; no new affirmative answers.', evidence_ids=[eid],
                    repair_episode=op.inputs['episode']))
                children = ['Q-range'] + [q['id'] for q in candidates] + [question_id(c) for c in newcols]
                updates.append(dict(id='Q0', reason='Retain failed routes and add open alternative interfaces.',
                    changes=dict(composition=dict(mode='custom', children=children,
                        rule='Target bound AND at least one sufficient interface for exactly the same domain.'))))
                outcome = 'progress' if newcols else 'inconclusive'
            else:
                qid = 'Q-range' if mode == 'bound' else op.inputs['question']
                yes = reply['within_bound'] if mode == 'bound' else reply['sufficient']
                node = dict(common, id=rid, kind='claim' if yes or mode == 'bound' else 'counterexample',
                    title='Checked result for ' + qid,
                    content='Exact full-domain check.' if yes else 'This obligation is false in the declared domain.',
                    status='observed', evidence_ids=[eid])
                if not yes and mode == 'check':
                    node.update(interface_witness=reply['witness'], refuted_interface=qid)
                    relations.append(dict(id='refutes-' + key, source=rid, type='refutes', target='H-' + qid,
                        reason='Equal interface values with different target values.'))
                added.append(node)
                updates.append(dict(id=qid, reason='Exact checked obligation; other routes and results retain their meaning.',
                    changes=dict(answer_status='answered_yes' if yes else 'answered_no', answer_ids=[rid])))
                outcome = 'progress' if yes else 'negative_result'
        return Result(outcome, mode.title() + ' completed under the unchanged model.',
            dict(add_nodes=added, add_relations=relations, add_inferences=inferences, update_questions=updates), [eid])

    def validate(self, view, op, result):
        evidence = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evidence) == 1, 'Missing worker evidence')
        record, path = self.artifact(evidence[0])
        require(result == self.result(view.graph, op, record, path), 'Unjustified worker effects')
