"""Attack the source-to-chain connection, not merely stochasticity/mean equations."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from examples.probability_bridge.cases import circuit_pair, noisy, zero_prior
from thinker.probability_bridge import compile_policy, validate_chain, analyze
from thinker.probability_proof import lean_source, replay, verifier
from thinker.observation_semantics import ObservationSource


class ObservationSemanticsTests(unittest.TestCase):
    def reject_in_lean(self, exported):
        # Verify that Python's old table checks still accept the corrupted export.
        for chain in exported['chains'].values(): validate_chain(chain)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/'Wrong.lean'; p.write_text(lean_source(exported))
            with self.assertRaisesRegex(RuntimeError, 'error:'):
                verifier().run_lean(p)

    def test_missing_source_is_not_retroactively_certified(self):
        e = compile_policy(**noisy()); e.pop('source_problem'); e['version'] = 1
        with self.assertRaisesRegex(ValueError, 'version-2 export'): lean_source(e)

    def test_changed_source_identity_rejected(self):
        e = compile_policy(**noisy()); e['source_problem']['budget'] = '100'
        with self.assertRaisesRegex(ValueError, 'source identity'): lean_source(e)

    def test_one_chain_cannot_be_silently_dropped(self):
        e = compile_policy(**noisy()); e['chains'].pop('A_reliable')
        with self.assertRaisesRegex(ValueError, 'model chain'): lean_source(e)

    def test_label_encoding_retains_zero_prior_worlds(self):
        e = compile_policy(**zero_prior()); labels = ObservationSource(e).labels()
        self.assertEqual(set(labels['worlds']), {'fast', 'slow'})
        self.assertEqual(len(labels['logical_pairs']), 4)
        self.assertEqual(set(labels['outcomes']), {'A','B','pass','fail'})

    def test_wrong_but_stochastic_kernel_is_rejected(self):
        e = compile_policy(**noisy()); c = e['chains']['A_reliable']
        c['transition'][0] = ['0', '4/5', '0', '0', '1/5', '0', '0']
        self.assertEqual(analyze(c,'finished')['expected_steps'], '2')
        self.reject_in_lean(e)

    def test_wrong_posterior_is_rejected(self):
        e = compile_policy(**noisy())
        e['chains']['A_reliable']['states'][0]['belief']['retained']['A_reliable']['posterior'] = {'fast':'3/4','slow':'1/4'}
        self.reject_in_lean(e)

    def test_deleting_prior_zero_logical_world_is_rejected(self):
        e = compile_policy(**zero_prior())
        for c in e['chains'].values():
            for s in c['states']:
                s['logical_candidates'] = [p for p in s['logical_candidates'] if p[1] == 'fast']
            c['resolved'] = [True]
        self.reject_in_lean(e)

    def test_missing_positive_branch_is_rejected(self):
        e = compile_policy(**circuit_pair()[0]); c = e['chains']['exact_c17']
        c.update(states=c['states'][:2],transition=[['0','1'],['0','1']],
                 cost=['1','0'],finished=[False,True],resolved=[False,True])
        self.reject_in_lean(e)

    def test_duplicate_history_is_rejected(self):
        e = compile_policy(**circuit_pair()[0]); c = e['chains']['exact_c17']
        c['states'][2]['history'] = deepcopy(c['states'][1]['history'])
        self.reject_in_lean(e)

    def test_wrong_continuation_is_rejected(self):
        e = compile_policy(**noisy()); c = e['chains']['A_reliable']
        c['states'][1]['continuation']['experiment'] = 'probe_B'
        self.reject_in_lean(e)

    def test_wrong_budget_is_rejected(self):
        e = compile_policy(**noisy()); c = e['chains']['A_reliable']
        c['states'][1]['remaining_budget'] = '2'
        self.reject_in_lean(e)

    def test_valid_model_specific_zero_branch_is_accepted(self):
        r = noisy()
        r['problem']['models'][0]['likelihood']['calibrate'] = {w:{'A':1,'B':0} for w in ('fast','slow')}
        e = compile_policy(**r)
        with tempfile.TemporaryDirectory() as d:
            receipt = replay(e, d)
            names = [t['name'] for t in receipt['generated_theorems']]
            self.assertIn('ThinkerProbability.Generated.C0_translation',names)
            self.assertIn('ThinkerProbability.Generated.C1_resolved_source_meaning',names)
            self.assertEqual(receipt['translation_validation']['input_sha256'],e['input_sha256'])


if __name__ == '__main__': unittest.main()
