"""Source addressing and graph admission tests, not research-quality evidence."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from thinker.paper_source import capture, make_spans, anchor
from thinker.paper_model import extraction_span_schema, validate, REVIEW
from thinker.paper_entry import run_paper, semantic_view, source_view, encoded
from thinker.store import read_graph
from test_paper_entry import ScriptedModel, extraction, TEXT


class SpanModel(ScriptedModel):
    def ask(self,purpose,prompt,schema,folder):
        if purpose == 'extraction-spans':
            self.calls.append((purpose,prompt))
            value=copy.deepcopy(self.extracted)
            ident=schema['properties']['questions']['items']['properties']['citations']['items']['properties']['span_id']['enum'][0]
            for group in ('questions','assumptions','claims'):
                for item in value[group]:item['citations']=[{'span_id':ident}]
            return value
        return super().ask(purpose,prompt,schema,folder)


class SpanTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        self.path=self.root/'paper.txt';self.path.write_text(TEXT)
    def tearDown(self):self.temp.cleanup()
    def source(self):return capture(self.path,self.root/'source',citation_mode='spans')

    def test_all_source_text_survives_partition(self):
        text=('Mixed col-\nlection α ≤ β.  Equation x² + y².\n'*350)+'Tail'
        self.path.write_text(text);source=self.source()
        self.assertEqual(''.join(s['text'] for s in source['spans']),text)
        self.assertEqual(''.join(s['text'] for s in source_view(source)),text)
        for span in source['spans']:
            a=anchor(source,{'span_id':span['id']})
            self.assertEqual(text[a['start']:a['end']],a['quote'])

    def test_repeated_text_has_unambiguous_coordinates(self):
        self.path.write_text('A repeated observation with context.\n'*100)
        source=self.source();first=anchor(source,{'span_id':source['spans'][0]['id']})
        second=anchor(source,{'span_id':source['spans'][1]['id']})
        self.assertEqual(first['quote'],second['quote'])
        self.assertNotEqual(first['start'],second['start'])

    def test_model_cannot_supply_rewritten_quote_with_span(self):
        source=self.source()
        with self.assertRaisesRegex(ValueError,'only span_id'):
            anchor(source,{'span_id':source['spans'][0]['id'],'quote':'Altered source'})

    def test_unknown_id_and_tampered_hash_rejected(self):
        source=self.source()
        with self.assertRaisesRegex(ValueError,'Unknown'):
            anchor(source,{'span_id':'P999-T999'})
        source['spans'][0]['text_sha256']='0'*64
        with self.assertRaisesRegex(ValueError,'mismatch'):
            anchor(source,{'span_id':source['spans'][0]['id']})

    def test_offset_tampering_rejected(self):
        source=self.source();source['spans'][0]['end']+=1
        with self.assertRaisesRegex(ValueError,'coordinates'):
            anchor(source,{'span_id':source['spans'][0]['id']})

    def test_generated_schema_does_not_allow_unknown_span(self):
        schema=extraction_span_schema(['P1-T001']);value=extraction()
        for group in ('questions','claims','assumptions'):
            for item in value[group]:item['citations']=[{'span_id':'P1-T001'}]
        validate(value,schema)
        value['questions'][0]['citations'][0]['span_id']='P1-T002'
        with self.assertRaisesRegex(ValueError,'enumeration'):validate(value,schema)

    def test_review_cannot_consume_budget_with_unbounded_note(self):
        value={r:dict(decision='revise',note='Concrete issue.') for r in REVIEW['properties']}
        validate(value,REVIEW)
        value['question']['note']='x'*801
        with self.assertRaisesRegex(ValueError,'bounded string'):validate(value,REVIEW)

    def test_default_entry_uses_spans_and_keeps_answers_open(self):
        model=SpanModel();run=self.root/'run'
        result=run_paper(self.path,run,model)
        self.assertEqual(result['accepted_steps'],2)
        self.assertEqual(result['citation_mode'],'spans')
        self.assertEqual(model.calls[0][0],'extraction-spans')
        g=read_graph(run)
        for node in g['nodes']:
            if node['kind']=='question':self.assertEqual(node['answer_status'],'open')
            for a in node.get('anchors',[]):
                self.assertIn('span_id',a);self.assertEqual(a['quote'],TEXT)

    def test_source_identity_still_protects_replay(self):
        run=self.root/'run';run_paper(self.path,run,SpanModel())
        p=run/'artifacts/paper/source.json';s=json.loads(p.read_text());s['spans'][0]['text']='changed'
        p.write_text(json.dumps(s))
        with self.assertRaises(ValueError):read_graph(run)

    def test_real_semantic_veto_still_blocks_exact_spans(self):
        model=SpanModel(veto=True)
        result=run_paper(self.path,self.root/'veto',model)
        self.assertEqual(result['accepted_steps'],0)
        self.assertEqual([k for k,_ in model.calls].count('extraction-spans'),2)
        revision=next(p for k,p in model.calls if k=='extraction-spans' and 'PREVIOUS PROPOSAL' in p)
        self.assertIn('Q1',revision)

    def test_reference_revision_identifies_each_broken_question(self):
        class RepairingModel(SpanModel):
            def ask(inner,purpose,prompt,schema,folder):
                if purpose == 'extraction-spans':
                    if not inner.calls:
                        value=super().ask(purpose,prompt,schema,folder)
                        value['questions'][0]['reported_answer_ids']=[]
                        q2=copy.deepcopy(value['questions'][0]);q2['id']='Q2'
                        q2['assumption_ids']=['A99'];value['questions'].append(q2)
                        return value
                    self.assertIn('Q1: paper_answer_status=partial',prompt)
                    self.assertIn('Q2: unknown assumption/claim IDs: A99',prompt)
                    self.assertIn('Q2: paper_answer_status=partial',prompt)
                    self.assertIn('PREVIOUS PROPOSAL',prompt)
                return super().ask(purpose,prompt,schema,folder)
        model=RepairingModel()
        result=run_paper(self.path,self.root/'reference-revision',model)
        self.assertEqual(result['accepted_steps'],2)

    def test_review_sees_exact_semantic_proposal_without_graph_duplication(self):
        model=SpanModel();run_paper(self.path,self.root/'compact-review',model)
        reviews=[p for k,p in model.calls if k=='four-riders-review']
        self.assertEqual(len(reviews),2)
        self.assertNotIn('PROPOSED DELTA:',reviews[0])
        self.assertIn('PROPOSED INTERPRETATION',reviews[0])
        self.assertIn('ACCEPTED PAPER INTERPRETATION',reviews[1])
        proposal=json.loads(reviews[0].split('separately):\n')[1])
        self.assertEqual(proposal['questions'][0]['question'],extraction()['questions'][0]['question'])
        self.assertEqual(proposal['questions'][0]['reported_answer_ids'],['C1'])

    def test_compact_view_preserves_semantics_and_arbitrary_locators(self):
        anchors=[{'quote':'source'}]
        data={'skills':['runtime metadata'],'nodes':[{'id':'E1','anchors':anchors,'locator':encoded(anchors)},
              {'id':'Q1','scope':'conditional','properties':{'skills':['a domain concept']}},
              {'id':'E2','anchors':anchors,'locator':'extra semantic context'}],
              'inferences':[{'premises':['A1','A2'],'conclusion':'C1'}]}
        result=semantic_view(data)
        self.assertNotIn('skills',result);self.assertNotIn('locator',result['nodes'][0])
        self.assertEqual(result['nodes'][1],data['nodes'][1])
        self.assertEqual(result['nodes'][2],data['nodes'][2])
        self.assertEqual(result['inferences'],data['inferences'])


if __name__=='__main__':unittest.main()
