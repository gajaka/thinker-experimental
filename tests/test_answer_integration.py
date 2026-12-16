"""Admission/history controls for the adapter, not research-quality tests."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from thinker.answer_integration import AnswerIntegrationWorkflow, run_integration
from thinker.paper_source import capture
from thinker.store import graph, read_graph


class ScriptedBackend:
    def __init__(self, links, veto=False, always_veto=False):
        self.links = links
        self.veto, self.always_veto = veto, always_veto
        self.calls = []
        self.review_count = 0

    def ask(self, purpose, prompt, schema, folder):
        if not folder.parent.is_dir():
            raise AssertionError('The transport requires its output parent directory.')
        self.calls.append((purpose, prompt))
        if purpose == 'links':
            value = copy.deepcopy(self.links)
            if self.review_count:
                value['links'][0]['relation'] = 'related'
            return value
        if purpose == 'compositions':
            return dict(decisions=[dict(probe_id='C1', decision='reject',
                reason='A finite sample does not imply the universal claim.',
                missing_or_used_bridge='Universal evidence is missing.', citations=[])])
        self.review_count += 1
        veto = self.always_veto or (self.veto and self.review_count == 1)
        return {r: dict(decision='revise' if veto else 'admit',
                        note='Revise answer scope.' if veto else 'Fixture review only.')
                for r in graph.RIDERS}


class AnswerIntegrationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        text = self.root / 'source.txt'
        text.write_text('A bounded experiment reports agreement for ten sensor trials.\n')
        self.source = capture(text, self.root / 'capture', citation_mode='spans')
        self.sources = {'A': self.source}
        self.packet = dict(questions=[dict(id='Q1', question='Does agreement always hold?'),
                                     dict(id='Q2', question='Can it inform a future experiment?')],
                           documents=[dict(id='A', role='Fixture source',
                               spans=[dict(id=s['id'], page=s['page'], text=s['text'])
                                      for s in self.source['spans']])])
        self.public = dict(questions=self.packet['questions'], composition_probes=[
            dict(id='C1', claim='Does a successful finite sample prove universal agreement?')])
        citation = [dict(document_id='A', span_id=self.source['spans'][0]['id'])]
        self.links = dict(results=[dict(id='R1', name='Ten observations',
            statement='A report of ten observations.', evidence_kind='reported_empirical_result',
            citations=citation)], links=[dict(result_id='R1', question_id=q, relation=label,
            answered_part='Ten trials reported.', conditions='Only the observed trials: ' + q,
            justification='The source reports a bounded trial.', remaining='Unobserved cases remain.',
            citations=citation) for q, label in [('Q1', 'partial'), ('Q2', 'prerequisite')]],
            unanswered_questions=['Q1', 'Q2'], suggested_scoped_questions=[], limitations=['Fixture only.'])
        self.run = self.root / 'run'
        inputs = self.run / 'artifacts/input'
        inputs.mkdir(parents=True)
        (inputs / 'inputs.json').write_text(json.dumps(self.packet))
        (inputs / 'public_task.json').write_text(json.dumps(self.public))

    def tearDown(self):
        self.temp.cleanup()

    def execute(self, backend):
        return run_integration(self.run, self.packet, self.public, self.sources, backend)

    def test_actual_engine_records_pair_specific_fields_without_closure(self):
        backend = ScriptedBackend(self.links)
        state = self.execute(backend)
        self.assertEqual(state['status'], 'partial')
        g = read_graph(self.run)
        self.assertEqual(g['revision'], 3)
        nodes = {n['id']: n for n in g['nodes']}
        self.assertEqual(nodes['AnswerLink-1']['answer_link']['relation'], 'partial')
        self.assertEqual(nodes['AnswerLink-2']['answer_link']['relation'], 'prerequisite')
        self.assertNotEqual(nodes['A-AnswerLink-1']['title'], nodes['A-AnswerLink-2']['title'])
        self.assertTrue(all(nodes[q]['answer_status'] == 'open' for q in ('Q1', 'Q2')))
        self.assertEqual(nodes['Result-R1']['status'], 'reported')
        self.assertEqual(len(backend.calls), 4)
        self.assertNotIn('finite sample prove', backend.calls[0][1])

    def test_semantic_veto_retains_old_draft_and_revises_before_admission(self):
        backend = ScriptedBackend(self.links, veto=True)
        self.execute(backend)
        g = read_graph(self.run)
        final = next(n for n in g['nodes'] if n['id'] == 'AnswerLink-1')
        self.assertEqual(final['answer_link']['relation'], 'related')
        old = json.loads((self.run / 'artifacts/model/call-001/structured-result.json').read_text())
        self.assertEqual(old['links'][0]['relation'], 'partial')
        self.assertEqual(len(backend.calls), 6)
        self.assertIn('Revise answer scope.', backend.calls[2][1])
        state = json.loads((self.run / 'engine.json').read_text())
        self.assertTrue(any(e['kind'] == 'revision_requested' for e in state['events']))

    def test_repeated_veto_never_admits_rejected_links(self):
        state = self.execute(ScriptedBackend(self.links, always_veto=True))
        self.assertEqual(state['status'], 'blocked')
        g = read_graph(self.run)
        self.assertEqual(g['revision'], 1)
        self.assertFalse(any('answer_link' in n for n in g['nodes']))

    def test_false_source_address_cannot_enter_graph(self):
        self.links['results'][0]['citations'][0]['span_id'] = 'NONEXISTENT'
        self.execute(ScriptedBackend(self.links))
        self.assertEqual(read_graph(self.run)['revision'], 1)

    def test_duplicate_pairs_rejected(self):
        self.links['links'].append(copy.deepcopy(self.links['links'][0]))
        self.execute(ScriptedBackend(self.links))
        self.assertEqual(read_graph(self.run)['revision'], 1)

    def test_missing_condition_is_not_accepted(self):
        self.links['links'][0]['conditions'] = ' '
        self.execute(ScriptedBackend(self.links))
        self.assertEqual(read_graph(self.run)['revision'], 1)

    def test_changed_frozen_packet_breaks_replay(self):
        self.execute(ScriptedBackend(self.links))
        (self.run / 'artifacts/input/inputs.json').write_text('{}')
        with self.assertRaises(ValueError):
            read_graph(self.run)


if __name__ == '__main__':
    unittest.main()
