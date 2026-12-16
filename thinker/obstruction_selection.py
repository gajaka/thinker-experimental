"""Select a next investigation using a scoped obstruction and preserved goals.

Closed, exact four-outcome sensor language. Mechanisms and costs are authored;
the policy does not know a successful candidate in advance. Screening does not
compute candidate variances. The ordinary Engine owns all review/admission.
Lean proves the mathematical schema; it does not verify this Python policy.
"""
import copy
from dataclasses import asdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from .contracts import Plan, Result, Review, Stop
from .obligations import fingerprint, require
from .store import graph as protocol

SCHEMA = 'four-outcome-obstruction-v1'
CONTEXT = 'C0'
CRITERIA = 'Find one registered sensor satisfying tracking, noise and delay together.'
LEAN_SOURCE = 'ThinkerLean/ObstructionSelection.lean'
FORMAL_THEOREM = 'Thinker.ObstructionSelection.obstruction'
ERRORS = {'independent': (0, 2, -2, 0), 'shared': (0, 0, 0, 0),
          'opposed': (2, 2, -2, -2)}


def valid_catalog(c):
    require(set(c) == {'schema', 'goal', 'candidates', 'theorem'}, 'Invalid study fields')
    require(c['schema'] == SCHEMA, 'Unknown model schema')
    require(c['theorem'] == FORMAL_THEOREM, 'Unsupported theorem binding')
    require(set(c['goal']) == {'noise_cap', 'deadline'}, 'Cannot weaken or add implicit goals')
    require(all(type(x) is int and x >= 0 for x in c['goal'].values()), 'Nonnegative integer goal required')
    require(isinstance(c['candidates'], list) and 0 < len(c['candidates']) <= 32, 'Expected 1..32 candidates')
    ids = []
    for item in c['candidates']:
        require(set(item) == {'id', 'model', 'cost', 'check_limit'}, 'Invalid candidate fields')
        ident = item['id']; ids.append(ident)
        require(isinstance(ident, str) and re.fullmatch(r'[a-z][a-z0-9-]{0,40}', ident), 'Invalid candidate ID')
        m = item['model']
        require(set(m) == {'coupling', 'gain', 'bias', 'amplitude', 'delay'}, 'Incomplete model')
        require(m['coupling'] in ERRORS, 'Unsupported coupling; new semantics require a new schema')
        require(all(type(m[k]) is int for k in ('gain', 'bias', 'amplitude', 'delay')), 'Exact integer model required')
        require(m['amplitude'] >= 0 and m['delay'] >= 0, 'Negative amplitude or delay')
        require(type(item['cost']) is int and item['cost'] > 0, 'Positive declared cost required')
        require(type(item['check_limit']) is int and 0 <= item['check_limit'] <= 4, 'Invalid check budget')
    require(len(set(ids)) == len(ids), 'Duplicate candidate')
    return c


def screen(c):
    """Discharge cheap preservation conditions; use the exact class theorem.

    Deliberately no call to the noise evaluator and no candidate-success label.
    The missing universal noise result stays OPEN for eligible candidates.
    """
    valid_catalog(c)
    rows = []
    for item in c['candidates']:
        m = item['model']; goal = c['goal']
        premises = dict(independent=m['coupling'] == 'independent', unit_gain=m['gain'] == 1,
                        nonzero_amplitude=m['amplitude'] >= 1, cap_below_two=goal['noise_cap'] < 2)
        blocked = all(premises.values())
        tracking = m['gain'] == 1 and m['bias'] == 0
        delay = m['delay'] <= goal['deadline']
        reasons = []
        if blocked: reasons.append('The checked class lower bound is 2, exceeding this noise cap; all four premises hold.')
        if not tracking: reasons.append('Mean a*x+b cannot equal x for every integer x: gain or bias violates tracking.')
        if not delay: reasons.append('The declared delay exceeds the unchanged deadline.')
        eligible = tracking and delay and not blocked
        if eligible: reasons.append('Preservation checks pass and the obstruction does not apply; noise remains unproved.')
        rows.append(dict(candidate=item['id'], model_hash=fingerprint(m), premises=premises,
                         class_blocked=blocked, tracking=tracking, delay=delay, eligible=eligible,
                         reasons=reasons))
    return rows


def measure(item):
    """Enumerate the entire probability space, not a random sample of inputs.

    Centering removes x; Lean's centered_output/first_moment/second_moment
    explain why x=0 suffices in this exact language. A prefix proves nothing.
    """
    m = item['model']; n = item['check_limit']
    values = [m['gain'] * m['amplitude'] * e + m['bias'] for e in ERRORS[m['coupling']]][:n]
    result = dict(outcomes_at_zero=values, checked=n, probability_denominator=4)
    if n == 4:
        mean = Fraction(sum(values), 4)
        variance = sum((Fraction(v)-mean)**2 for v in values) / 4
        result.update(mean=[mean.numerator, mean.denominator], variance=[variance.numerator, variance.denominator])
    return result


def validate_measure(item, data):
    """Separate checker: reconstruct outcome values and the raw-moment identity."""
    m = item['model']; count = item['check_limit']
    expected_keys = {'outcomes_at_zero', 'checked', 'probability_denominator'}
    if count == 4: expected_keys |= {'mean', 'variance'}
    require(set(data) == expected_keys, 'Unexpected measurement fields')
    require(type(data['checked']) is int and data['checked'] == count and data['probability_denominator'] == 4,
            'Incomplete domain or changed probabilities')
    pairs = {'independent': [(1,1),(1,-1),(-1,1),(-1,-1)],
             'shared': [(1,1),(1,1),(-1,-1),(-1,-1)],
             'opposed': [(1,-1),(1,-1),(-1,1),(-1,1)]}[m['coupling']]
    values = [m['gain'] * m['amplitude'] * (a-b) + m['bias'] for a,b in pairs[:count]]
    require(data['outcomes_at_zero'] == values, 'Incorrect finite outcomes')
    if count == 4:
        for key in ('mean', 'variance'):
            require(isinstance(data[key], list) and len(data[key]) == 2
                    and all(type(x) is int for x in data[key]) and data[key][1] > 0, 'Invalid rational')
        mean = Fraction(sum(values), 4)
        variance = Fraction(sum(v*v for v in values), 4) - mean*mean
        require(data['mean'] == [mean.numerator, mean.denominator]
                and data['variance'] == [variance.numerator, variance.denominator], 'Incorrect moments')


def common():
    return dict(context=CONTEXT, origin='Executed bounded obstruction-selection benchmark')


def result_node(ident, title, content, evidence):
    return dict(common(), id=ident, kind='claim', title=title, content=content,
                status='derived', evidence_ids=[evidence])


def answer(qid, support, yes):
    return dict(id=qid, reason='Exact scoped evidence; other candidates and requirements retain their meanings.',
                changes=dict(answer_status='answered_yes' if yes else 'answered_no',
                             answer_ids=[support]))


def evidence_node(path, run, ident):
    path = path.resolve()
    require(path.is_relative_to(run), 'Evidence outside run')
    return dict(common(), id=ident, kind='evidence', title='Exact decision and checking record',
                content='Bound to the complete goal, model, theorem schema and retained candidates.',
                evidence_kind='checker', locator=path.name,
                artifact=dict(path=str(path.relative_to(run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))


class ObstructionPolicy:
    def __init__(self, run):
        self.run = Path(run).resolve()

    def artifact(self, node):
        p = (self.run / node['artifact']['path']).resolve()
        require(p.is_relative_to(self.run), 'Evidence outside run')
        raw = p.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == node['artifact']['sha256'], 'Changed evidence')
        return json.loads(raw), p

    def inputs(self, g):
        nodes = {n['id']: n for n in g['nodes']}
        c = valid_catalog(copy.deepcopy(nodes['study']['selection_catalog']))
        original, _ = self.artifact(nodes['input-evidence'])
        require(original == c, 'Changed goal, candidates or theorem binding')
        proof, _ = self.artifact(nodes['formal-evidence'])
        require(proof['schema'] == SCHEMA and proof['theorem'] == FORMAL_THEOREM
                and proof['verification']['status'] == 'PASS', 'Unverified obstruction input')
        require(proof['verification']['input_sha256'][LEAN_SOURCE] ==
                hashlib.sha256(proof['source'].encode()).hexdigest(), 'Formal source/report mismatch')
        require(FORMAL_THEOREM in [e['name'] for e in proof['axioms']['entries']], 'Theorem absent from audit')
        for item in c['candidates']:
            require(nodes['M-'+item['id']]['model'] == item['model'], 'Changed candidate definition')
        return c, nodes

    def state(self, g):
        c, nodes = self.inputs(g)
        screened = 'screening' in nodes
        attempts = {}
        if screened:
            data, path = self.artifact(nodes['screen-evidence'])
            require(data == self.screen_record(c), 'Corrupt screening or omitted theorem premise')
            self.check_delta(g, self.screen_result(c, path))
        for item in c['candidates']:
            ident = item['id']
            if 'attempt-'+ident not in nodes: continue
            require(screened, 'Check before screening')
            data, path = self.artifact(nodes['check-evidence-'+ident])
            require(data['schema'] == SCHEMA and data['catalog_hash'] == fingerprint(c)
                    and data['candidate'] == ident and data['model_hash'] == fingerprint(item['model']), 'Wrong result binding')
            require(set(data) == {'schema','catalog_hash','candidate','model_hash','measurement'}, 'Invalid check record')
            validate_measure(item, data['measurement'])
            expected = self.check_result(c, item, path, data['measurement'])
            self.check_delta(g, expected)
            attempts[ident] = expected.delta['add_nodes'][-1]['selection_attempt']
        return c, screened, attempts

    @staticmethod
    def check_delta(g, result):
        nodes = {n['id']: n for n in g['nodes']}
        for n in result.delta.get('add_nodes', []):
            require(nodes.get(n['id']) == n, 'Changed admitted result')
        for field, graph_field in [('add_relations','relations'),('add_inferences','inferences')]:
            require(all(x in g[graph_field] for x in result.delta.get(field, [])), 'Missing retained inference')

    def screen_record(self, c):
        return dict(schema=SCHEMA, catalog_hash=fingerprint(c), theorem=FORMAL_THEOREM,
                    goal=c['goal'], assessments=screen(c),
                    scope='A fixed schema checks applicability; eligible does not mean successful.')

    def screen_result(self, c, path):
        eid = 'screen-evidence'
        nodes = [evidence_node(path, self.run, eid)]
        updates, inferences = [], []
        for row in screen(c):
            ident = row['candidate']
            for key in ('tracking','delay'):
                rid = key+'-'+ident
                nodes.append(result_node(rid, key.title()+' judgment: '+ident,
                    '%s = %s for the exact candidate and unchanged goal.' % (key,row[key]),eid))
                inferences.append(dict(id=key+'-inference-'+ident,premise_mode='all',
                    premises=['moment-theorems','M-'+ident,'study'],conclusions=[rid],evidence_ids=[eid],
                    rule='Apply the exact tracking iff schema or compare the declared delay with the fixed deadline.'))
                updates.append(answer('Q-'+ident+'-'+key, rid, row[key]))
            if row['class_blocked']:
                rid = 'obstructed-'+ident
                nodes.append(result_node(rid, 'Noise target impossible in this class: '+ident,
                    'Independent errors, unit gain, amplitude >= 1 and cap < 2 jointly imply variance >= 2 > cap.',eid))
                inferences.append(dict(id='class-inference-'+ident, premise_mode='all',
                    premises=['class-theorem','M-'+ident,'study'], conclusions=[rid], evidence_ids=[eid],
                    rule='Instantiate the fixed obstruction theorem; every premise is recomputed in the screening record.'))
                updates.append(answer('Q-'+ident+'-noise',rid,False))
            if row['class_blocked'] or not row['tracking'] or not row['delay']:
                rid = 'excluded-'+ident
                nodes.append(result_node(rid,'Candidate cannot meet the full goal: '+ident,
                    'At least one required conjunct is refuted; this does not refute other mechanisms.',eid))
                premises = (['obstructed-'+ident] if row['class_blocked'] else
                            ['tracking-'+ident] if not row['tracking'] else ['delay-'+ident])
                inferences.append(dict(id='exclude-inference-'+ident, premise_mode='all',premises=premises,
                    conclusions=[rid],evidence_ids=[eid],rule='One false required conjunct refutes this candidate.'))
                updates.append(answer('Q-'+ident,rid,False))
        nodes.append(dict(common(),id='screening',kind='construction',title='Scoped screening completed',
            content='Every candidate retained with reasons; no unblocked noise result inferred.', evidence_ids=[eid]))
        return Result('progress','Recorded obstruction applicability and preservation checks; eligible noise questions stay open.',
                      dict(add_nodes=nodes,add_inferences=inferences,update_questions=updates),[eid])

    def check_result(self, c, item, path, measurement):
        validate_measure(item, measurement)
        ident = item['id']; eid = 'check-evidence-'+ident
        eligible = next(r for r in screen(c) if r['candidate']==ident)
        require(eligible['eligible'], 'Cannot claim a check for an excluded candidate')
        nodes = [evidence_node(path,self.run,eid)]
        updates, inferences = [], []
        verdict = 'inconclusive'
        if measurement['checked']==4:
            variance = Fraction(*measurement['variance'])
            yes = variance <= c['goal']['noise_cap']
            verdict = 'established' if yes else 'refuted'
            rid = 'noise-'+ident
            nodes.append(result_node(rid,'Noise judgment: '+ident,
                'Exact variance %s %s cap %s; complete four-outcome distribution, all integer signals.' %
                (variance,'<=' if yes else '>',c['goal']['noise_cap']),eid))
            inferences.append(dict(id='noise-inference-'+ident,premise_mode='all',
                premises=['moment-theorems','M-'+ident,'study'],conclusions=[rid],evidence_ids=[eid],
                rule='Centering removes x. Enumerate all four equiprobable outcomes and compare the exact variance with the unchanged cap.'))
            updates.append(answer('Q-'+ident+'-noise',rid,yes))
            final = 'full-'+ident
            nodes.append(result_node(final,'Full goal '+verdict+': '+ident,
                'This same candidate %s tracking, noise and delay together.' % ('satisfies' if yes else 'fails'),eid))
            inferences.append(dict(id='full-inference-'+ident,premise_mode='all',
                premises=['tracking-'+ident,rid,'delay-'+ident],conclusions=[final],evidence_ids=[eid],
                rule='Conjoin the three judgments for the exact same candidate and goal; success requires all three true.'))
            updates.append(answer('Q-'+ident,final,yes))
            if yes: updates.append(answer('Q0',final,True))
        nodes.append(dict(common(),id='attempt-'+ident,kind='construction',title='Check attempt: '+ident,
            content='Incomplete checking stays unresolved; leaving an obstructed class is not a success proof.',
            evidence_ids=[eid],selection_attempt=dict(candidate=ident,verdict=verdict,catalog_hash=fingerprint(c))))
        return Result('inconclusive' if verdict=='inconclusive' else 'progress' if verdict=='established' else 'negative_result',
            'Candidate %s: %s; original goal and previous results retained.' % (ident,verdict),
            dict(add_nodes=nodes,add_inferences=inferences,update_questions=updates),[eid])

    def decide(self, view):
        c, screened, attempts = self.state(view.graph)
        if any(f.get('stage') != 'resume' for f in view.feedback):
            return Stop('blocked','A rejected action requires a corrected contract; no bypass of review.')
        if not screened:
            a = dict(id='screen',action='Apply the scoped class obstruction and inspect preservation requirements',
                skill='thinker-assumptions',operation='inspect_preservation',targets=['study'],
                expected_gain='Distinguish impossible parameter tuning from unproved mechanisms.',cost='One bounded screening pass.',
                reason='Check every theorem premise and all unchanged requirements before selecting an experiment.',
                evidence_plan='Store every premise, exclusion reason and still-open obligation.',
                selection_action=dict(schema=SCHEMA,catalog_hash=fingerprint(c),kind='screen'))
            return Plan([a],'screen','Applicability must be established before the class theorem can exclude a route.')
        successes = sorted(k for k,v in attempts.items() if v['verdict']=='established')
        if successes:
            return Stop('complete','One exact candidate satisfies the unchanged composite goal.', ['full-'+successes[0]])
        rows = {r['candidate']:r for r in screen(c)}
        candidates = []
        for item in sorted(c['candidates'],key=lambda x:(x['cost'],x['id'])):
            ident=item['id']; row=rows[ident]
            available=row['eligible'] and ident not in attempts
            reason=' '.join(row['reasons'])
            if ident in attempts: reason += ' Recorded check: '+attempts[ident]['verdict']+'.'
            candidates.append(dict(id='check:'+ident,action='Check the exact noise obligation of '+ident,
                skill='thinker-insight',operation='experiment',targets=['Q-'+ident+'-noise'],
                expected_gain='Establish or refute noise for this mechanism; incomplete enumeration stays unresolved.',
                cost=str(item['cost'])+' declared units',reason=reason,
                evidence_plan='Exact rational moments over all four equiprobable outcomes.',eligible=available,
                selection_action=dict(schema=SCHEMA,catalog_hash=fingerprint(c),kind='check',candidate=ident)))
        available=[a for a in candidates if a['eligible']]
        if not available:
            return Stop('partial','No unattempted admissible candidate remains. This is not impossibility for all mechanisms.')
        return Plan(candidates,available[0]['id'],
            'Among unblocked candidates preserving tracking and delay, check the lowest declared cost, then ID. '
            'This is a transparent local policy, not an optimality or guaranteed-success theorem.')


class ObstructionExecutor:
    def __init__(self, policy): self.policy=policy

    def execute(self, view, action, skill, workspace):
        c,_,_=self.policy.state(view.graph)
        request=action['selection_action']
        require(request['catalog_hash']==fingerprint(c),'Stale execution')
        path=workspace/'selection.json'
        if request['kind']=='screen':
            record=self.policy.screen_record(c)
            path.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
            return self.policy.screen_result(c,path)
        item=next(x for x in c['candidates'] if x['id']==request['candidate'])
        data=measure(item)
        record=dict(schema=SCHEMA,catalog_hash=fingerprint(c),candidate=item['id'],
                    model_hash=fingerprint(item['model']),measurement=data)
        path.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
        return self.policy.check_result(c,item,path,data)

    def revise(self, view, action, skill, result, feedback, workspace): return result


class ObstructionReviewer:
    def __init__(self, policy): self.policy=policy

    def assess(self, rider, instructions, context):
        try:
            require(rider in protocol.RIDERS,'Unknown Rider')
            expected=self.policy.decide(context.view)
            require(context.proposal==asdict(expected),'Changed candidate selection, target or stop claim')
            c,_,_=self.policy.state(context.view.graph)
            if context.stage=='completion':
                require(isinstance(expected,Stop) and expected.status=='complete','Unsupported completion')
            else:
                require(isinstance(expected,Plan),'No executable plan')
                action=next(a for a in expected.candidates if a['id']==expected.selected)
                require(context.skill is not None and context.skill.name==action['skill']
                        and context.skill.operation==action['operation'],'Wrong skill')
                if context.stage=='after':
                    result=context.result
                    require(isinstance(result,Result),'Missing result')
                    evidence=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence']
                    require(len(evidence)==1,'Missing or extra evidence')
                    record,path=self.policy.artifact(evidence[0])
                    if action['selection_action']['kind']=='screen':
                        require(record==self.policy.screen_record(c),'Changed theorem premises or screening')
                        wanted=self.policy.screen_result(c,path)
                    else:
                        ident=action['selection_action']['candidate']
                        item=next(x for x in c['candidates'] if x['id']==ident)
                        require(set(record)=={'schema','catalog_hash','candidate','model_hash','measurement'}
                                and record['schema']==SCHEMA and record['catalog_hash']==fingerprint(c)
                                and record['candidate']==ident and record['model_hash']==fingerprint(item['model']),
                                'Wrong model/goal evidence binding')
                        wanted=self.policy.check_result(c,item,path,record['measurement'])
                    require(result==wanted,'Unsupported conclusion, missing obligation or changed graph delta')
                else: require(context.stage=='before','Unknown review stage')
            notes=dict(
                question='The same signal domain and conjunction of tracking, noise and delay are retained for one candidate.',
                assumptions='Every class-theorem premise is recomputed in a closed typed schema; no inference from its converse.',
                insight='Excluded and unselected alternatives remain visible; cost orders only admissible unattempted checks.',
                justification='Complete exact enumeration is distinct from partial work; historical formal evidence is not a new Lean invocation.')
            return Review('admit',notes[rider])
        except (KeyError,ValueError,TypeError,OSError,StopIteration) as exc:
            return Review('revise',str(exc))
