#!/usr/bin/env python3
"""Thinker journal and graph protocol. No model calls or semantic proof checking."""
import argparse
import copy
import fcntl
import hashlib
import json
import os
import re
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

RIDERS = ('question', 'assumptions', 'insight', 'justification')
KINDS = {'goal', 'question', 'assumption', 'claim', 'insight', 'construction',
         'invariant', 'counterexample', 'evidence', 'limitation', 'system', 'functionality'}
RESULTS = {'claim', 'insight', 'invariant', 'counterexample'}
STATUSES = {'candidate', 'reported', 'observed', 'derived', 'refuted', 'formal_record'}
ANSWERS = {'open', 'partial', 'answered', 'answered_yes', 'answered_no', 'answered_conditionally'}
WORK = {'candidate', 'active', 'blocked', 'deferred', 'retired'}
RELATIONS = {'serves', 'depends_on', 'refines', 'restricts', 'opens', 'motivates',
             'challenges', 'refutes', 'supersedes', 'derived_from', 'has_source', 'supports'}
UPDATE_FIELDS = {'work_status', 'answer_status', 'answer_ids', 'interest', 'composition'}
SKILL_ROOT = Path(__file__).resolve().parents[2]
CAPABILITIES = Path(__file__).resolve().parents[1] / 'references/capabilities.json'


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def text(value, label):
    require(isinstance(value, str) and bool(value.strip()), label + ' must be nonempty text')


def items(value, label):
    require(isinstance(value, list), label + ' must be a list')
    return value


def mapping(value, label):
    require(isinstance(value, dict), label + ' must be an object')
    return value


def refs(value, available, label, nonempty=False):
    items(value, label)
    require(all(isinstance(x, str) for x in value), label + ' must contain IDs')
    require(len(value) == len(set(value)), label + ' has duplicate IDs')
    require(not nonempty or bool(value), label + ' cannot be empty')
    require(all(x in available for x in value), label + ' references a missing object')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def skill_catalog():
    """Read discovery metadata; the host loads an entrypoint only when needed."""
    catalog = read(CAPABILITIES)
    require(catalog['version'] == 1, 'Unsupported skills catalog')
    entries = copy.deepcopy(catalog['skills'])
    for entry in entries:
        path = SKILL_ROOT / entry['name'] / 'SKILL.md'
        content = path.read_text(encoding='utf-8')
        front = re.match(r'^---\n(.*?)\n---', content, re.S)
        require(front is not None, 'Missing skill frontmatter')
        name = re.search(r'^name:\s*(.+)$', front.group(1), re.M)
        description = re.search(r'^description:\s*(.+)$', front.group(1), re.M)
        require(name is not None and name.group(1).strip('"\' ') == entry['name'], 'Skill name mismatch')
        require(description is not None, 'Missing skill description')
        entry['description'] = description.group(1).strip('"\' ')
        entry['entrypoint'] = str(path)
    return entries


def snapshot_skills(run):
    """Keep the actual instructions used by this run, independent of future edits."""
    entries = skill_catalog()
    folder = run / 'artifacts/skills'
    folder.mkdir(parents=True, exist_ok=True)
    for entry in entries:
        source = Path(entry.pop('entrypoint'))
        sha = digest(source)
        relative = 'artifacts/skills/' + sha + '.md'
        target = run / relative
        content = source.read_text(encoding='utf-8')
        if not target.exists():
            atomic_write(target, content)
        require(digest(target) == sha, 'Skill snapshot content mismatch')
        entry['artifact'] = dict(path=relative, sha256=sha)
    return entries


def validate_skills(g, run):
    entries = items(g['skills'], 'skills')
    names = [e['name'] for e in entries]
    require(len(names) == len(set(names)), 'Duplicate skill name')
    require({e['role'] for e in entries} >= set(RIDERS) | {'orchestrator'}, 'Missing core skill role')
    for entry in entries:
        text(entry['name'], 'skill name')
        text(entry['description'], 'skill description')
        mapping(entry['operations'], 'skill operations')
        for operation, contract in entry['operations'].items():
            text(operation, 'operation name')
            refs(contract['targets'], KINDS, 'skill target kinds', True)
            text(contract['input'], 'skill input contract')
            text(contract['output'], 'skill output contract')
        artifact = entry['artifact']
        path = (run / artifact['path']).resolve()
        require(not Path(artifact['path']).is_absolute() and path.is_relative_to(run.resolve()),
                'Skill snapshot path escapes run')
        require(path.is_file() and digest(path) == artifact['sha256'], 'Skill snapshot changed or missing')


def skill_receipt(g, name, operation):
    text(name, 'selected skill name')
    text(operation, 'selected operation')
    entries = {e['name']: e for e in g['skills']}
    require(name in entries, 'Unknown selected skill')
    entry = entries[name]
    require(operation in entry['operations'], 'Operation does not belong to selected skill')
    return dict(name=name, operation=operation, sha256=entry['artifact']['sha256'])


def atomic_write(path, value):
    path = Path(path)
    fd, tmp = tempfile.mkstemp(prefix='.' + path.name, dir=str(path.parent))
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as stream:
            stream.write(value)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def write_json(path, value):
    atomic_write(path, json.dumps(value, ensure_ascii=False, indent=2) + '\n')


@contextmanager
def locked(run):
    with (run / '.lock').open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        yield


def acyclic(pairs, label):
    children = {}
    for a, b in pairs:
        children.setdefault(a, set()).add(b)
    active, done = set(), set()

    def visit(node):
        require(node not in active, 'Circular ' + label)
        if node in done:
            return
        active.add(node)
        for child in children.get(node, ()):
            visit(child)
        active.remove(node)
        done.add(node)
    for node in children:
        visit(node)


def question(ident, title, context='C0', purpose='Clarify the research goal.'):
    return dict(id=ident, kind='question', title=title, content=title, context=context,
                origin='user request', meaning=title, purpose=purpose, goal_ids=['G0'],
                assumption_ids=[], answer_contract='Acceptance criteria are not yet specified.',
                expected_insight='Clarify what can be established for the goal.',
                work_status='candidate', answer_status='open', answer_ids=[],
                interest=dict(level='unknown', reason='Needs the initial Four Riders assessment.',
                              revisit_when='After meaning and assumptions are clarified.'),
                composition=dict(mode='leaf', children=[], rule='No decomposition recorded.'))


def resolved(status):
    return status == 'answered' or status.startswith('answered_')


def validate_graph(g, run):
    require(g.get('protocol_version', 1) in (1, 2), 'Unsupported graph protocol')
    require(type(g['revision']) is int and g['revision'] >= 0, 'Invalid graph revision')
    if g.get('protocol_version', 1) == 2:
        validate_skills(g, run)
        history = items(g['skill_history'], 'skill history')
        require(len(history) == g['revision'], 'Skill history does not match graph revision')
        for revision, event in enumerate(history, 1):
            require(event['revision'] == revision, 'Skill history is out of order')
            skill_receipt(g, event['skill'], event['operation'])
            text(event['action'], 'skill history action')
            require(event['outcome'] in {'progress', 'negative_result', 'inconclusive', 'tool_failure'},
                    'Invalid skill history outcome')
    contexts = {c['id']: c for c in items(g['contexts'], 'contexts')}
    require(len(contexts) == len(g['contexts']), 'Duplicate context ID')
    for c in contexts.values():
        text(c['id'], 'context ID')
        text(c['description'], 'context description')
    nodes = {n['id']: n for n in items(g['nodes'], 'nodes')}
    require(len(nodes) == len(g['nodes']), 'Duplicate node ID')
    require(not (set(nodes) & set(contexts)), 'Node/context IDs overlap')
    require(g['goal_id'] in nodes and nodes[g['goal_id']]['kind'] == 'goal', 'Missing goal')
    result_ids, question_ids = set(), set()
    evidence_ids = {n['id'] for n in nodes.values() if n['kind'] == 'evidence'}
    decomposition = []
    for n in nodes.values():
        require(n['kind'] in KINDS, 'Unknown node kind')
        for key in ('id', 'title', 'content', 'origin'):
            text(n[key], key)
        require(n['context'] in contexts, 'Unknown node context: ' + n['id'])
        if n['kind'] in RESULTS:
            result_ids.add(n['id'])
            require(n['status'] in STATUSES, 'Invalid result status')
            refs(n['evidence_ids'], evidence_ids, 'result evidence', n['status'] != 'candidate')
            if n['status'] == 'formal_record':
                require(any(nodes[e]['evidence_kind'] == 'checker' for e in n['evidence_ids']),
                        'Formal record requires checker evidence')
        if n['kind'] == 'evidence':
            require(n['evidence_kind'] in {'source', 'experiment', 'derivation', 'checker'},
                    'Invalid evidence kind')
            text(n['locator'], 'evidence locator')
            artifact = mapping(n['artifact'], 'artifact')
            relative = Path(artifact['path'])
            require(not relative.is_absolute(), 'Evidence path must be relative to the run')
            path = (run / relative).resolve()
            require(path.is_relative_to(run.resolve()), 'Evidence escapes the run directory')
            require(path.is_file(), 'Missing evidence file: ' + str(relative))
            require(re.fullmatch(r'[0-9a-f]{64}', artifact['sha256']) is not None,
                    'Invalid evidence SHA256')
            require(digest(path) == artifact['sha256'], 'Evidence content changed: ' + str(relative))
        if n['kind'] == 'question':
            question_ids.add(n['id'])
            for key in ('meaning', 'purpose', 'answer_contract', 'expected_insight'):
                text(n[key], 'question ' + key)
            refs(n['goal_ids'], nodes, 'question goals', True)
            require(all(nodes[x]['kind'] == 'goal' for x in n['goal_ids']), 'Invalid goal type')
            refs(n['assumption_ids'], nodes, 'question assumptions')
            require(all(nodes[x]['kind'] == 'assumption' for x in n['assumption_ids']),
                    'Invalid assumption type')
            require(n['work_status'] in WORK, 'Invalid work status')
            require(n['answer_status'] in ANSWERS, 'Invalid answer status')
            require(n['answer_status'] != 'answered' or g.get('protocol_version', 1) == 2,
                    'Generic answered status requires protocol version 2')
            interest = mapping(n['interest'], 'interest')
            require(interest['level'] in {'unknown', 'high', 'medium', 'low'}, 'Invalid interest level')
            text(interest['reason'], 'interest reason')
            text(interest['revisit_when'], 'interest revisit condition')
            comp = mapping(n['composition'], 'composition')
            require(comp['mode'] in {'leaf', 'all', 'any', 'custom'}, 'Invalid composition mode')
            refs(comp['children'], nodes, 'subquestions')
            require(all(nodes[x]['kind'] == 'question' for x in comp['children']),
                    'Subquestion must be a question')
            text(comp['rule'], 'answer composition rule')
            require((comp['mode'] == 'leaf') == (not comp['children']),
                    'Non-leaf composition needs children; leaf must have none')
            decomposition.extend((n['id'], c) for c in comp['children'])
            refs(n['answer_ids'], nodes, 'question answers')
    acyclic(decomposition, 'subquestion structure')
    for ident in question_ids:
        n = nodes[ident]
        if n['answer_status'] != 'open':
            require(bool(n['answer_ids']), 'Answered/partial question lacks an answer artifact')
        for ans in n['answer_ids']:
            require(ans in result_ids and nodes[ans]['status'] != 'candidate',
                    'Question answer must be a supported result')
            require(nodes[ans]['context'] == n['context'],
                    'Answer context mismatch; create a scoped transfer result')
        if resolved(n['answer_status']):
            comp = n['composition']
            completed = [resolved(nodes[c]['answer_status']) for c in comp['children']]
            if comp['mode'] == 'all':
                require(all(completed), 'Composite question has unresolved required children')
            elif comp['mode'] == 'any':
                require(any(completed), 'No alternative subquestion is resolved')
    relation_ids = set()
    for e in items(g['relations'], 'relations'):
        text(e['id'], 'relation ID')
        require(e['id'] not in relation_ids, 'Duplicate relation ID')
        relation_ids.add(e['id'])
        require(e['type'] in RELATIONS, 'Unknown relation type')
        require(e['source'] in nodes and e['target'] in nodes, 'Dangling relation')
        text(e['reason'], 'relation reason')
    inference_ids, concluded, proof_edges = set(), set(), []
    for j in items(g['inferences'], 'inferences'):
        text(j['id'], 'inference ID')
        require(j['id'] not in inference_ids, 'Duplicate inference ID')
        inference_ids.add(j['id'])
        require(j['premise_mode'] == 'all', 'Joint premises must remain joint')
        refs(j['premises'], nodes, 'inference premises', True)
        require(all(nodes[p]['kind'] not in {'question', 'goal', 'evidence'} for p in j['premises']),
                'Questions, goals and evidence references are not proposition premises')
        require(all(nodes[p].get('status') not in {'candidate', 'refuted'} for p in j['premises']),
                'Unsupported or refuted claim used as an established inference premise')
        refs(j['conclusions'], result_ids, 'inference conclusions', True)
        refs(j['evidence_ids'], evidence_ids, 'inference evidence', True)
        text(j['rule'], 'inference rule')
        if len({nodes[x]['context'] for x in j['premises'] + j['conclusions']}) > 1:
            text(j.get('context_bridge'), 'cross-context justification')
        concluded.update(j['conclusions'])
        proof_edges.extend((p, c) for p in j['premises'] for c in j['conclusions'])
    acyclic(proof_edges, 'inference justification')
    for ident in result_ids:
        require(nodes[ident]['status'] != 'derived' or ident in concluded,
                'Derived result lacks an explicit inference')
    return g


def review(value, label):
    mapping(value, label)
    require(set(value) == set(RIDERS), 'All four Riders must review ' + label)
    for rider in RIDERS:
        mapping(value[rider], rider)
        require(value[rider]['decision'] == 'admit', rider + ' requests revision at ' + label)
        text(value[rider]['note'], rider + ' review note')


def validate_decision(g, choice):
    """Validate action selection before execution as well as at graph admission."""
    old_ids = {n['id'] for n in g['nodes']}
    choice = mapping(choice, 'decision')
    candidates = items(choice['candidates'], 'candidates')
    require(bool(candidates), 'At least one considered action is required')
    candidate_ids = []
    catalog = {e['name']: e for e in g.get('skills', [])}
    old_nodes = {n['id']: n for n in g['nodes']}
    for c in candidates:
        for key in ('id', 'action', 'expected_gain', 'cost', 'reason', 'evidence_plan'):
            text(c[key], 'candidate ' + key)
        refs(c['targets'], old_ids, 'candidate targets', True)
        if g.get('protocol_version', 1) == 2:
            skill_receipt(g, c.get('skill'), c.get('operation'))
            contract = catalog[c['skill']]['operations'][c['operation']]
            require(all(old_nodes[x]['kind'] in contract['targets'] for x in c['targets']),
                    'Selected skill operation has incompatible target types')
        candidate_ids.append(c['id'])
    require(len(set(candidate_ids)) == len(candidate_ids), 'Duplicate candidate action')
    require(choice['selected'] in candidate_ids, 'Selected action was not considered')
    text(choice['reason'], 'action selection reason')
    return next(c for c in candidates if c['id'] == choice['selected'])


def advance(g, packet, run):
    require(set(packet) == {'base_revision','decision','reviews','execution','add_contexts',
                           'add_nodes','add_relations','add_inferences','update_questions'},
            'Unknown or missing packet fields')
    require(packet['base_revision'] == g['revision'], 'Stale base revision')
    review(packet['reviews']['before'], 'before')
    review(packet['reviews']['after'], 'after')
    old_ids = {n['id'] for n in g['nodes']}
    selected = validate_decision(g, packet['decision'])
    execution = mapping(packet['execution'], 'execution')
    if g.get('protocol_version', 1) == 2:
        require(execution.get('skill_use') == skill_receipt(g, selected['skill'], selected['operation']),
                'Execution skill receipt does not match the selected skill and operation')
    require(execution['outcome'] in {'progress', 'negative_result', 'inconclusive', 'tool_failure'},
            'Invalid execution outcome')
    text(execution['summary'], 'execution summary')
    new = copy.deepcopy(g)
    for field in ('contexts', 'nodes', 'relations', 'inferences'):
        new[field].extend(copy.deepcopy(items(packet['add_' + field], 'add_' + field)))
    byid = {n['id']: n for n in new['nodes']}
    updated = set()
    for update in items(packet['update_questions'], 'update_questions'):
        ident = update['id']
        require(ident in old_ids and byid[ident]['kind'] == 'question', 'Update target is not an existing question')
        require(ident not in updated, 'Question updated twice in one packet')
        updated.add(ident)
        text(update['reason'], 'question update reason')
        changes = mapping(update['changes'], 'question changes')
        require(bool(changes) and set(changes) <= UPDATE_FIELDS,
                'Semantic question fields are immutable; create a new related question')
        byid[ident].update(copy.deepcopy(changes))
    refs(execution['evidence_ids'], {x for x,n in byid.items() if n['kind']=='evidence'},
         'execution evidence')
    new['revision'] += 1
    if g.get('protocol_version', 1) == 2:
        new.setdefault('skill_history', []).append(dict(revision=new['revision'],
            skill=selected['skill'], operation=selected['operation'], action=selected['action'],
            outcome=execution['outcome']))
    return validate_graph(new, run)


def replay(journal, run):
    require(journal['schema_version'] in (1, 2), 'Unsupported journal version')
    require(journal['initial'].get('protocol_version', 1) == journal['schema_version'],
            'Journal and graph protocol version mismatch')
    require(type(journal['max_steps']) is int and journal['max_steps'] > 0, 'Invalid step limit')
    require(len(journal['events']) <= journal['max_steps'], 'Step limit exceeded')
    g = validate_graph(copy.deepcopy(journal['initial']), run)
    require(g['revision'] == 0, 'Initial revision must be zero')
    for event in journal['events']:
        g = advance(g, event, run)
    return g


def render(g):
    ns = {n['id']: n for n in g['nodes']}
    qs = {i:n for i,n in ns.items() if n['kind']=='question'}
    children = {c for n in qs.values() for c in n['composition']['children']}
    out = ['THINKER RESEARCH GRAPH', 'Goal: ' + ns[g['goal_id']]['title'],
           'Revision: ' + str(g['revision']), '', 'QUESTIONS AND SUBQUESTIONS']
    seen = set()

    def branch(ident, prefix='', connector=''):
        n = qs[ident]
        shared = ident in seen
        out.append(prefix + connector + ident + ' [' + n['answer_status'] + '] ' + n['title']
                   + (' [shared reference]' if shared else ''))
        if shared:
            return
        seen.add(ident)
        pad = prefix + ('    ' if connector == '`-- ' else '|   ' if connector else '')
        out.extend([pad + '  Meaning: ' + n['meaning'], pad + '  Purpose: ' + n['purpose'],
                    pad + '  Interest: ' + n['interest']['level'] + ' -- ' + n['interest']['reason'],
                    pad + '  Answers: ' + (', '.join(n['answer_ids']) or '(open)'),
                    pad + '  Composition: ' + n['composition']['mode'] + ' -- ' + n['composition']['rule']])
        for i,c in enumerate(n['composition']['children']):
            branch(c, pad, '`-- ' if i == len(n['composition']['children'])-1 else '+-- ')
    for ident in qs:
        if ident not in children:
            branch(ident)
    out += ['', 'JOINT INFERENCES']
    for j in g['inferences']:
        out.append(j['id'] + ': {' + ', '.join(j['premises']) + '} + evidence {' +
                   ', '.join(j['evidence_ids']) + '} -> ' + ', '.join(j['conclusions']))
        out.append('  ' + j['rule'])
    out += ['', 'TYPED RELATIONS']
    out += [e['source'] + ' --' + e['type'] + '--> ' + e['target'] + ': ' + e['reason']
            for e in g['relations']]
    out += ['', 'OTHER OBJECTS']
    out += [n['id'] + ' [' + n['kind'] + '; ' + n.get('status','record') + '] ' + n['title']
            for n in ns.values() if n['kind'] != 'question']
    if g.get('skill_history'):
        out += ['', 'SKILLS USED']
        out += [str(s['revision']) + ': ' + s['skill'] + ' / ' + s['operation'] +
                ' -> ' + s['outcome'] + ' -- ' + s['action'] for s in g['skill_history']]
    out += ['', 'Record validation checks structure and file identity, not the truth of scientific claims.']
    return '\n'.join(out) + '\n'


def export(g, run):
    write_json(run / 'graph.json', g)
    atomic_write(run / 'GRAPH.txt', render(g))


def init(run, goal, initial_question, max_steps=20):
    require(type(max_steps) is int and max_steps > 0, 'Step limit must be positive')
    run.mkdir(parents=True, exist_ok=True)
    with locked(run):
        require(not (run/'journal.json').exists(), 'Run already exists')
        g = dict(protocol_version=2, skills=snapshot_skills(run), skill_history=[], revision=0, goal_id='G0',
                 contexts=[dict(id='C0', description='Initial context; scope and assumptions need clarification.')],
                 nodes=[dict(id='G0',kind='goal',title=goal,content=goal,context='C0',origin='user request'),
                        question('Q0',initial_question,purpose=goal)],
                 relations=[dict(id='R0',source='Q0',type='serves',target='G0',reason='Initial research inquiry.')],
                 inferences=[])
        validate_graph(g,run)
        write_json(run/'journal.json',dict(schema_version=2,max_steps=max_steps,initial=g,events=[]))
        export(g,run)
    return g


def packet_template(g):
    packet = dict(base_revision=g['revision'],
                decision=dict(candidates=[],selected='',reason=''),
                reviews={phase:{r:dict(decision='revise',note='') for r in RIDERS}
                         for phase in ('before','after')},
                execution=dict(outcome='inconclusive',summary='',evidence_ids=[]),
                add_contexts=[],add_nodes=[],add_relations=[],add_inferences=[],update_questions=[])
    if g.get('protocol_version', 1) == 2:
        packet['execution']['skill_use'] = None
    return packet


def apply(run, packet):
    with locked(run):
        journal=read(run/'journal.json')
        g=replay(journal,run)
        require(len(journal['events']) < journal['max_steps'], 'Accepted-step limit reached')
        new=advance(g,packet,run)
        journal['events'].append(copy.deepcopy(packet))
        write_json(run/'journal.json',journal)
        export(new,run)
        return new


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='command',required=True)
    p=sub.add_parser('skills');p.add_argument('--run',type=Path)
    for command in ('init','packet','check','apply','validate','show','export','load-skill'):
        p=sub.add_parser(command)
        p.add_argument('--run',required=True,type=Path)
        if command=='init':
            p.add_argument('--goal',required=True);p.add_argument('--question',required=True)
            p.add_argument('--max-steps',type=int,default=20)
        if command=='packet':p.add_argument('--out',required=True,type=Path)
        if command in ('check','apply'):p.add_argument('--packet',required=True,type=Path)
        if command=='load-skill':
            p.add_argument('--name',required=True);p.add_argument('--operation',required=True)
    args=parser.parse_args();run=args.run.resolve() if args.run else None
    try:
        if args.command=='skills':
            entries = replay(read(run/'journal.json'),run).get('skills',[]) if run else skill_catalog()
            print(json.dumps(entries,ensure_ascii=False,indent=2));return
        if args.command=='init':g=init(run,args.goal,args.question,args.max_steps)
        elif args.command=='apply':g=apply(run,read(args.packet))
        else:
            journal=read(run/'journal.json');g=replay(journal,run)
            if args.command=='packet':
                require(not args.out.exists(),'Packet output already exists')
                write_json(args.out,packet_template(g))
            elif args.command=='check':
                require(len(journal['events'])<journal['max_steps'],'Accepted-step limit reached')
                g=advance(g,read(args.packet),run)
            elif args.command=='export':export(g,run)
            elif args.command=='show':
                print(render(g),end='');return
            elif args.command=='load-skill':
                require(g.get('protocol_version',1)==2,'Legacy run has no skill snapshots; start a version 2 run')
                receipt=skill_receipt(g,args.name,args.operation)
                entry=next(e for e in g['skills'] if e['name']==args.name)
                print(json.dumps(dict(receipt=receipt,contract=entry['operations'][args.operation],
                      reference_base=str(SKILL_ROOT/args.name),
                      instructions=(run/entry['artifact']['path']).read_text(encoding='utf-8'),
                      scope='Instructions for the host agent; this command does not execute the skill.'),
                      ensure_ascii=False,indent=2));return
        print(json.dumps(dict(status='PASS',command=args.command,revision=g['revision'],
                              nodes=len(g['nodes']),inferences=len(g['inferences']),
                              scope='Structure and evidence identity; no semantic proof check.')))
    except (Invalid,KeyError,TypeError,ValueError,OSError,RecursionError) as exc:
        print(json.dumps(dict(status='REJECTED',error=str(exc))),file=sys.stderr)
        sys.exit(1)


if __name__=='__main__':main()
