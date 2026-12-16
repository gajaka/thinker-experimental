"""Executable checks over an explicitly transcribed paper contract.

The host supplies semantic interpretation and source anchors. This module does
not read scientific meaning from prose. The unchanged shared research planner
selects operations; this adapter only exposes checks and validates their results.
"""
from fractions import Fraction
import json
from pathlib import Path
import hashlib
import re

from .contracts import Result
from .research import Fact, Literal, Operation, Study, Handler, Registry, require, digest


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def normalize(text):
    return ' '.join(text.split())


def interval_check(domain, properties, anchor):
    """Intersect rational bounds; affine bounds use the supplied fixed anchor."""
    result = {}
    def value(v):
        if isinstance(v, dict):
            require(set(v) == {'offset', 'anchor_coefficient'}, 'Invalid affine bound')
            return Fraction(v['offset']) + Fraction(v['anchor_coefficient']) * Fraction(anchor)
        return Fraction(v)
    for name, property in properties.items():
        bounds = {k: [Fraction(a), Fraction(b)] for k, (a, b) in domain.items()}
        require(all(a <= b for a, b in bounds.values()), 'Invalid original domain')
        for rule in property['bounds']:
            field = rule['field']; require(field in bounds, 'Unknown coordinate')
            if 'lower' in rule: bounds[field][0] = max(bounds[field][0], value(rule['lower']))
            if 'upper' in rule: bounds[field][1] = min(bounds[field][1], value(rule['upper']))
        empty = [k for k, (a, b) in bounds.items() if a > b]
        result[name] = dict(nonempty=not empty, empty_coordinates=empty,
            bounds={k: list(map(str, v)) for k, v in bounds.items()},
            witness=None if empty else {k: str((a+b)/2) for k, (a,b) in bounds.items()})
    return result


def pareto_check(rows, directions):
    """Exact comparisons of displayed values, without an invented utility score."""
    require(directions and all(v in ('min', 'max') for v in directions.values()), 'Invalid metric directions')
    require(len({r['id'] for r in rows}) == len(rows), 'Duplicate row')
    result = {}
    for group in sorted({r['group'] for r in rows}):
        group_rows = [r for r in rows if r['group'] == group]
        values = {r['id']: tuple(Fraction(r[k]) * (1 if d == 'max' else -1)
                                for k,d in directions.items()) for r in group_rows}
        dominated = {}
        for a, av in values.items():
            dominated[a] = sorted(b for b,bv in values.items() if b != a and
                all(x >= y for x,y in zip(bv,av)) and any(x > y for x,y in zip(bv,av)))
        result[group] = dict(frontier=sorted(a for a in values if not dominated[a]), dominated_by=dominated,
            empirical_pass_attack_gap=[r['id'] for r in group_rows if Fraction(r['cacc']) == 100 and Fraction(r['csec']) < 100])
    return result


def scope_check(evidence):
    require(evidence['domain'] == 'continuous', 'Unsupported domain contract')
    require(evidence['evaluation'] == 'finite-sampling-and-bounded-attack', 'Unsupported evidence contract')
    require(evidence['certificate'] is None, 'A certificate needs its own verifier')
    return dict(universal_established=False, universal_refuted_by_this_check=False,
                reported_evidence='Finite evaluations and bounded adversarial search.',
                missing=['A pinned model and exact property/domain/normalization binding.',
                         'A checked universal certificate or a validated input witness for that binding.'],
                reason='This evidence form alone does not establish a universal statement; a failed proof or missing certificate is not a refutation.')


class PaperAnalysisAdapter:
    def __init__(self, run):
        self.run = Path(run).resolve()
        self.contract_path = self.run/'artifacts/contract.json'
        self.contract = json.loads(self.contract_path.read_text())
        self.contract_hash = sha(self.contract_path)

    def records(self, g):
        require(sha(self.contract_path) == self.contract_hash, 'Changed paper contract')
        model = next(n for n in g['nodes'] if n['id'] == 'paper-contract')
        require(model['contract'] == self.contract, 'Changed graph interpretation')
        rows = [n for n in g['nodes'] if 'paper_check' in n]
        require(len({n['paper_check']['kind'] for n in rows}) == len(rows), 'Duplicate paper finding')
        return {n['paper_check']['kind']: n for n in rows}

    def sources(self):
        c = self.contract
        for name, h in c['source_hashes'].items():
            p = (self.run/'artifacts/sources'/name).resolve()
            require(p.is_relative_to(self.run/'artifacts/sources') and p.is_file() and sha(p) == h, 'Source identity mismatch: '+name)
        pages = json.loads((self.run/'artifacts/sources/pages.json').read_text())
        pages = {r['page']: r['text'] for r in pages}
        for bundle in c['annotations']:
            for anchor in bundle['anchors']:
                require(anchor['page'] in pages and normalize(anchor['span']) in normalize(pages[anchor['page']]), 'Unmatched source anchor')
        for row in c['rows']:
            require(normalize(row['source_span']) in normalize(pages[row['page']]), 'Unmatched table row')
            cells = [normalize(x) for x in row['source_span'].splitlines() if x.strip()]
            require(len(cells) == 4 and cells[0] == row['logic'], 'Changed table label or column count')
            sci = re.fullmatch(r'([\d.]+) × 10−(\d+)', cells[1])
            require(sci is not None and int(sci[2]) <= 20, 'Unsupported displayed RMSE encoding')
            displayed = Fraction(sci[1]) / (10 ** int(sci[2]))
            require(Fraction(row['rmse']) == displayed and Fraction(row['cacc']) == Fraction(cells[2])
                    and Fraction(row['csec']) == Fraction(cells[3]), 'Numeric transcription differs from source row')
            require(displayed >= 0 and 0 <= Fraction(row['cacc']) <= 100 and 0 <= Fraction(row['csec']) <= 100, 'Invalid displayed metric range')
        return dict(pages=len(pages), anchors=sum(len(b['anchors']) for b in c['annotations']),
                    table_rows=len(c['rows']), pdf_sha256=c['source_hashes']['paper.pdf'],
                    semantic_boundary='Source identity and anchors checked. The supplied interpretation and numeric transcription were prepared and reviewed by the host.')

    def compute(self, kind, g):
        c = self.contract; records = self.records(g)
        self.sources()  # Source identity remains a precondition of every check.
        if kind == 'source': return self.sources()
        if kind == 'domains': return interval_check(c['domain'], c['properties'], c['anchor_x'])
        if kind == 'table': return pareto_check(c['rows'], c['metric_directions'])
        if kind == 'scope': return scope_check(c['evidence_contract'])
        if kind == 'followups':
            result = []
            for name, row in records['domains']['paper_check']['value'].items():
                if not row['nonempty']:
                    result.append(dict(id='next-domain-'+name, title='Which source definition should govern the '+name+' precondition?',
                        meaning='Resolve the coordinate or bound mismatch before making a non-vacuous property claim.',
                        basis=['domains'], reason='Literal interval intersection is empty in '+', '.join(row['empty_coordinates'])+'.'))
            groups = [name for name,r in records['table']['paper_check']['value'].items() if len(r['frontier']) > 1]
            if groups:
                result.append(dict(id='next-tradeoff', title='Which accuracy and constraint trade-off is acceptable?',
                    meaning='Supply an externally justified metric priority or acceptance threshold for choosing among the nondominated reported rows.',
                    basis=['table'], reason='Several incomparable rows remain in '+', '.join(groups)+'.'))
            if not records['scope']['paper_check']['value']['universal_established']:
                result.append(dict(id='next-certificate', title='What evidence would settle the universal property for a fixed model?',
                    meaning='Bind a model and precise property, then obtain a checked certificate or validate a counterexample.',
                    basis=['scope','domains'], reason='Finite metric results are not a universal certificate.'))
            return result
        if kind == 'assessment':
            return dict(source_version=c['version'], assessment='Source interpretation and scoped computations completed.',
                checked=['source','domains','table','scope'], universal_established=False,
                empty_preconditions=[k for k,v in records['domains']['paper_check']['value'].items() if not v['nonempty']],
                followup_questions=[r['id'] for r in records['followups']['paper_check']['value']],
                limits=['No original checkpoint, training, flight experiment or referenced-paper reproduction was performed.',
                        'The host supplied the paper interpretation; the shared engine chose and executed the registered checks.'])
        raise ValueError('Unknown paper check')

    def snapshot(self, g):
        records = self.records(g); facts=[]; ops=[]
        definitions = [
            ('source', (), 'thinker-justification','inspect_source','check',1,True),
            ('domains', ('source',), 'thinker-assumptions','inspect_context','check',1,False),
            ('table', ('source',), 'thinker-insight','experiment','check',2,False),
            ('scope', ('source',), 'thinker-justification','review_evidence','check',1,False),
            ('followups', ('domains','table','scope'), 'thinker-question-explore','open_from_insight','expand',1,True),
            ('assessment', ('source','domains','table','scope','followups'), 'thinker-justification','review_evidence','derive',0,False)]
        for kind, deps, skill, operation, family, cost, control in definitions:
            fact = self.contract['tasks'][kind]
            facts.append(Fact(kind, dict(contract=digest(self.contract), meaning=fact['meaning']),
                              (records[kind]['id'],) if kind in records else (), (), control))
            if kind == 'followups' and 'domains' not in records:
                continue
            targets = ('paper-result-domains',) if kind == 'followups' else ('Q-'+kind,)
            ops.append(Operation('paper:'+kind, fact['title'], skill, operation, targets, 'paper-analysis',
                dict(kind=kind,contract=digest(self.contract)), tuple(Literal(d) for d in deps), (kind,), (), family, cost,
                fact['purpose'], 'Recompute the declared check, validate exact source bindings and preserve the scope of every claim.',
                dict(progress='Retain an attributed source result or scoped calculation.',tool_failure='No supported conclusion.')))
        return Study('paper-analysis:'+digest(self.contract), self.contract['goal'], ((Literal('assessment'),),), tuple(facts), tuple(ops))

    def result(self, kind, value, ev):
        c=self.contract; control=kind in ('source','followups')
        node=dict(id='paper-result-'+kind, kind='claim', context='C0', status='derived',
            origin='Executed check over host-transcribed original paper',title=c['tasks'][kind]['title'],
            content=json.dumps(value,sort_keys=True),evidence_ids=[ev['id']],paper_check=dict(kind=kind,value=value))
        nodes=[ev,node];relations=[];inferences=[]
        if kind != 'assessment':
            premises = ['paper-contract'] if kind == 'source' else ['paper-contract','paper-result-source']
            if kind == 'followups': premises += ['paper-result-domains','paper-result-table','paper-result-scope']
            inferences.append(dict(id='paper-inference-'+kind,premise_mode='all',premises=premises,
                conclusions=[node['id']],evidence_ids=[ev['id']],
                rule='Execute the declared '+kind+' check under the retained source interpretation; the result has only that explicit scope.'))
        updates=[dict(id='Q-'+kind,reason='Fulfilled this scoped evidence-analysis question.',changes=dict(answer_status='answered',answer_ids=[node['id']]))]
        if kind=='source':
            for b in c['annotations']:
                n=dict(id=b['id'],kind='claim',context='C0',origin=c['version'],title=b['title'],content=b['meaning'],
                       status='reported',source_anchors=b['anchors'],evidence_ids=[ev['id']])
                nodes.append(n)
                if b.get('question'):
                    updates.append(dict(id=b['question'],reason='Attributed definition; not a proof that a network satisfies it.',
                        changes=dict(answer_status='answered',answer_ids=[n['id']])))
                relations.append(dict(id='source-link-'+b['id'],source=n['id'],type='depends_on',target='paper-contract',reason='Exact source version and supplied interpretation retained.'))
        if kind in ('domains','table','scope'):
            relations.append(dict(id='basis-'+kind,source=node['id'],type='depends_on',target='paper-result-source',reason='Computation is conditional on the checked source transcription.'))
        if kind=='followups':
            for item in value:
                from .store import graph
                q=graph.question(item['id'],item['title'],purpose=item['reason'])
                q.update(meaning=item['meaning'],answer_contract=item['meaning'],
                         origin='Declared question template activated by an executed check; not open-ended invention.',
                         interest=dict(level='high',reason=item['reason'],revisit_when='The exact specification, acceptable trade-off or proof evidence changes.'))
                nodes.append(q)
                for basis in item['basis']:
                    relations.append(dict(id=item['id']+'-'+basis,source='paper-result-'+basis,type='opens',target=item['id'],reason=item['reason']))
            if value:
                updates[0]['changes']['composition']=dict(mode='custom',children=[x['id'] for x in value],
                    rule='This question records which follow-ups were opened; resolving them is subsequent work.')
        if kind=='assessment':
            updates.append(dict(id='Q0',reason='Completed the reading/checking task; the universal scientific question remains open.',changes=dict(answer_status='answered',answer_ids=[node['id']])))
            inferences.append(dict(id='paper-assessment-inference',premise_mode='all',
                premises=['paper-result-domains','paper-result-table','paper-result-scope'],conclusions=[node['id']],
                evidence_ids=[ev['id']],rule='Combine only the scoped numerical and evidence-form assessments; do not infer a universal network theorem.'))
        return Result('progress',c['tasks'][kind]['title'],dict(add_nodes=nodes,add_relations=relations,add_inferences=inferences,update_questions=updates),[ev['id']])

    def evidence(self,path,kind):
        return dict(id='paper-evidence-'+kind,kind='evidence',context='C0',origin='Executed paper-contract checker',
            title='Check record: '+kind,content='Result and exact contract/source identities; source attribution is not experimental reproduction.',
            evidence_kind='derivation',locator=str(path.relative_to(self.run)),artifact=dict(path=str(path.relative_to(self.run)),sha256=sha(path)))

    def execute(self,view,op,skill,workspace):
        kind=op.inputs['kind'];value=self.compute(kind,view.graph);path=workspace/'paper-check.json'
        path.write_text(json.dumps(dict(contract=digest(self.contract),kind=kind,value=value),indent=2,sort_keys=True)+'\n')
        return self.result(kind,value,self.evidence(path,kind))

    def validate(self,view,op,result):
        kind=op.inputs['kind'];require(op in self.snapshot(view.graph).operations,'Unbound paper operation')
        evs=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence'];require(len(evs)==1,'Missing check evidence')
        path=(self.run/evs[0]['artifact']['path']).resolve();require(path.is_relative_to(self.run) and path.is_file(),'Invalid evidence path')
        value=self.compute(kind,view.graph)
        require(json.loads(path.read_text())==dict(contract=digest(self.contract),kind=kind,value=value),'Altered scientific check result')
        require(result==self.result(kind,value,self.evidence(path,kind)),'Unsupported graph update or conclusion')

    def registry(self):
        skills=(('thinker-justification','inspect_source'),('thinker-assumptions','inspect_context'),
                ('thinker-insight','experiment'),('thinker-justification','review_evidence'),
                ('thinker-question-explore','open_from_insight'))
        r=Registry();r.register('paper-analysis',Handler(skills,self.execute,self.validate));return r
