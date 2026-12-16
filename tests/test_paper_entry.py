"""Fixture tests of source/admission boundaries, NOT discovery benchmarks."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from thinker.paper_entry import PaperWorkflow, run_paper as run_paper_new
from thinker.paper_model import EXTRACTION, validate
from thinker.paper_source import anchor, capture
from thinker.store import graph, read_graph

TEXT = 'Can two sensors agree? We assume a stable clock. We report agreement on ten trials.\n'
def run_paper(*args, **kwargs):
    # Retain coverage of the original quote contract as the default moves to spans.
    return run_paper_new(*args, citation_mode='quotes', **kwargs)
def citation(quote): return dict(segment_id='P1-S1', quote=quote)

def extraction():
    return dict(title='Fixture', summary='A testing fixture, not independent discovery.',
        assumptions=[dict(id='A1', statement='Stable clock', scope='Fixture trials',
                          citations=[citation('We assume a stable clock.')])],
        claims=[dict(id='C1', statement='Agreement on ten trials', scope='Fixture trials',
                     citations=[citation('We report agreement on ten trials.')])],
        questions=[dict(id='Q1',question='Can two sensors agree?',kind='explicit',
                        meaning='Agreement of two sensors',purpose='Compare observations',scope='Fixture trials',
                        answer_contract='A comparison under the stated clock assumption',expected_insight='When agreement holds',
                        parent_ids=[],assumption_ids=['A1'],paper_answer_status='partial',reported_answer_ids=['C1'],
                        citations=[citation('Can two sensors agree?')])], limitations=['Fixture only'])

def directions():
    return dict(directions=[dict(id='D1',question='What changes with clock drift?',meaning='Probe drift',
        purpose='Check dependence on timing',scope='Two sensors',answer_contract='Compare drift/no drift',
        expected_insight='Sensitivity to clock error',basis_ids=['A1','Q1'],assumptions=['Drift can be measured'],
        next_step='Measure drift',positive_result='Agreement persists',negative_result='Identify sensitivity',
        cost_and_feasibility='Requires sensors',novelty_limit='No literature search')],selected_id='D1',
        comparison='Conditional fixture preference',uncertainty='No actual data',reversal_condition='Clock drift is negligible')

class ScriptedModel:
    def __init__(self, extracted=None, veto=False):
        self.extracted=extracted or extraction();self.veto=veto;self.calls=[]
    def ask(self, purpose, prompt, schema, folder):
        self.calls.append((purpose,prompt))
        if purpose=='extraction':return copy.deepcopy(self.extracted)
        if purpose=='directions':return directions()
        return {r:dict(decision='revise' if self.veto else 'admit',note='Deterministic control fixture')
                for r in graph.RIDERS}


class PaperEntryTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        self.input=self.root/'paper.txt';self.input.write_text(TEXT)
    def tearDown(self):self.temp.cleanup()
    def source(self):return capture(self.input,self.root/'capture')
    def workflow(self):
        run=self.root/'unit';source=capture(self.input,run)
        graph.init(run,'Read fixture','What is investigated?')
        return PaperWorkflow(run,source,ScriptedModel())

    def test_raw_text_runs_through_engine_and_journal(self):
        backend=ScriptedModel();run=self.root/'run'
        report=run_paper(self.input,run,backend)
        self.assertEqual(report['accepted_steps'],2)
        self.assertEqual(report['status'],'partial')
        self.assertEqual([p for p,_ in backend.calls],['extraction','four-riders-review','directions','four-riders-review'])
        g=read_graph(run);q=next(n for n in g['nodes'] if n['id']=='Q1')
        self.assertEqual(q['paper_answer_status'],'partial')
        self.assertEqual(q['answer_status'],'open')
        self.assertEqual(q['answer_ids'],[])
        self.assertEqual(next(n for n in g['nodes'] if n['id']=='C1')['status'],'reported')
        self.assertEqual(next(n for n in g['nodes'] if n['id']=='D1')['extraction_kind'],'generated')
        self.assertIn('Conditional recommendation',(run/'PAPER_REPORT.md').read_text())

    def test_exact_anchor_coordinates(self):
        s=self.source();a=anchor(s,citation('We assume a stable clock.'))
        self.assertEqual(s['pages'][a['page']-1][a['start']:a['end']],a['quote'])
    def test_paraphrase_is_not_a_quote(self):
        with self.assertRaises(ValueError):anchor(self.source(),citation('We assumed a stable clock.'))
    def test_unknown_segment_rejected(self):
        with self.assertRaises(ValueError):anchor(self.source(),dict(segment_id='no',quote='some quote here'))
    def test_ambiguous_quote_rejected(self):
        self.input.write_text(TEXT+TEXT)
        with self.assertRaises(ValueError):anchor(self.source(),citation('Can two sensors agree?'))
    def test_linebreak_hyphenation_must_remain_exact(self):
        self.input.write_text('An independent col-\nlection of sensor readings is retained.\n')
        source = self.source()
        quote = 'independent col-\nlection of sensor readings'
        self.assertEqual(anchor(source, citation(quote))['quote'], quote)
        with self.assertRaises(ValueError):
            anchor(source, citation('independent collection of sensor readings'))
    def test_revision_feedback_lists_all_invalid_citations(self):
        x = extraction()
        x['assumptions'][0]['citations'] = [citation('We assume')]
        x['claims'][0]['citations'] = [citation('This finding was not in the source.')]
        with self.assertRaises(ValueError) as error:
            self.workflow().extraction_delta(x)
        self.assertIn('A1 citation 1', str(error.exception))
        self.assertIn('C1 citation 1', str(error.exception))
    def test_citation_revision_can_address_all_defects_before_admission(self):
        class RepairingModel(ScriptedModel):
            def ask(inner, purpose, prompt, schema, folder):
                if purpose == 'extraction' and not inner.calls:
                    inner.calls.append((purpose, prompt))
                    x = extraction()
                    x['assumptions'][0]['citations'] = [citation('We assume')]
                    x['claims'][0]['citations'] = [citation('A finding absent from the source.')]
                    return x
                if purpose == 'extraction':
                    self.assertIn('A1 citation 1', prompt)
                    self.assertIn('C1 citation 1', prompt)
                return super().ask(purpose, prompt, schema, folder)
        run = self.root/'repaired'
        report = run_paper(self.input, run, RepairingModel())
        self.assertEqual(report['accepted_steps'], 2)
        self.assertEqual(read_graph(run)['revision'], 2)
    def test_no_silent_truncation(self):
        with self.assertRaises(ValueError):capture(self.input,self.root/'short',max_chars=10)
    def test_empty_text_rejected(self):
        self.input.write_text(' ')
        with self.assertRaises(ValueError):self.source()
    def test_reported_answer_needs_claim(self):
        x=extraction();x['questions'][0]['reported_answer_ids']=[]
        with self.assertRaises(ValueError):self.workflow().extraction_delta(x)
    def test_missing_assumption_rejected(self):
        x=extraction();x['questions'][0]['assumption_ids']=['A99']
        with self.assertRaises(ValueError):self.workflow().extraction_delta(x)
    def test_subquestion_cycle_rejected(self):
        x=extraction();q2=copy.deepcopy(x['questions'][0]);q2['id']='Q2';q2['parent_ids']=['Q1']
        x['questions'][0]['parent_ids']=['Q2'];x['questions'].append(q2)
        with self.assertRaises(ValueError):self.workflow().extraction_delta(x)
    def test_missing_direction_basis_rejected(self):
        d=directions();d['directions'][0]['basis_ids']=['Q404']
        with self.assertRaises(ValueError):self.workflow().direction_delta(d,dict(nodes=[]))
    def test_invalid_selection_rejected(self):
        d=directions();d['selected_id']='D99'
        with self.assertRaises(ValueError):self.workflow().direction_delta(d,dict(nodes=[]))
    def test_direction_can_cite_goal_and_source_limitation_with_question(self):
        d=directions();d['directions'][0]['basis_ids']=['G0','Q1','L-paper']
        current=dict(nodes=[dict(id=i,kind=k) for i,k in
                           [('G0','goal'),('Q1','question'),('L-paper','limitation')]])
        self.assertTrue(self.workflow().direction_delta(d,current)['add_nodes'])
    def test_goal_alone_is_not_a_research_basis(self):
        d=directions();d['directions'][0]['basis_ids']=['G0','Q0']
        current=dict(nodes=[dict(id='G0',kind='goal'),dict(id='Q0',kind='question')])
        with self.assertRaises(ValueError):self.workflow().direction_delta(d,current)
    def test_model_veto_does_not_mutate_graph(self):
        run=self.root/'rejected';r=run_paper(self.input,run,ScriptedModel(veto=True))
        self.assertEqual(r['accepted_steps'],0);self.assertEqual(r['status'],'blocked')
        self.assertEqual(read_graph(run)['revision'],0)
    def test_fabricated_quote_does_not_mutate_graph(self):
        x=extraction();x['claims'][0]['citations']=[citation('This quote is not in the paper.')]
        run=self.root/'forged';r=run_paper(self.input,run,ScriptedModel(extracted=x))
        self.assertEqual(r['accepted_steps'],0)
    def test_existing_run_never_overwritten(self):
        run=self.root/'existing';run.mkdir();(run/'precious.txt').write_text('retain')
        with self.assertRaises(FileExistsError):run_paper(self.input,run,ScriptedModel())
        self.assertEqual((run/'precious.txt').read_text(),'retain')
    def test_schema_rejects_extra_proof_assertion(self):
        x=extraction();x['verified']=True
        with self.assertRaises(ValueError):validate(x,EXTRACTION)
    def test_source_tampering_breaks_replay(self):
        run=self.root/'tamper';run_paper(self.input,run,ScriptedModel())
        (run/'artifacts/paper/source.json').write_text('{}')
        with self.assertRaises(ValueError):read_graph(run)


if __name__=='__main__':unittest.main()
