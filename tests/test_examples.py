"""Independent checks for the portable examples. No network or model required."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from examples.alsomitra_support import study as support
from examples.mobile_choice import study as mobile
from examples.paper_reading import evidence, rejection


class PublicExamples(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.out = self.root/"result"
        quiet = contextlib.redirect_stdout(io.StringIO())
        quiet.__enter__()
        self.addCleanup(quiet.__exit__, None, None, None)

    def test_withdrawal(self):
        state = support.study()
        self.assertEqual(len(state["cases"]), 6)
        self.assertEqual(state["cases"]["C1"], "unsupported")
        self.assertEqual(len(state["withdrawal"]), 23)
        self.assertEqual(state["withdrawal"]["a_supported_translations"],
                         ["c_L01", "c_L03", "r_framework_scope"])

    def test_evidence_and_fresh_solutions(self):
        evidence.run(self.out)
        summary = json.loads((self.out/"summary.json").read_text())
        self.assertEqual(summary["candidates"], {"planned":[5], "myopic":[1,5]})
        with self.assertRaises(FileExistsError):
            evidence.run(self.out)

    def test_incorrect_model_claim_fails_fresh_experiment(self):
        wrong = json.loads((evidence.HERE/"extraction.json").read_text())["response"]
        wrong["identified_by"] = "both"
        with patch.object(evidence, "MLXModel") as backend:
            backend.return_value.ask.return_value = wrong
            with self.assertRaisesRegex(ValueError, "simulation does not support"):
                evidence.run(self.out, live=self.root)
        self.assertFalse((self.out/"summary.json").exists())

    def test_no_claim_admitted_on_rejection(self):
        rejection.run(self.out)
        result = json.loads((self.out/"paper_result.json").read_text())
        self.assertEqual((result["status"], result["accepted_steps"], result["semantic_calls"]),
                         ("blocked", 0, 4))

    def test_review_cannot_be_used_with_a_changed_prompt(self):
        calls = json.loads((rejection.HERE/"proposals.json").read_text())["calls"]
        replay = rejection.Replay(calls)
        with self.assertRaisesRegex(ValueError, "prompt"):
            replay.ask(calls[0]["purpose"], "altered prompt", {}, self.out)

    def test_no_invented_device_benchmark(self):
        mobile.run(self.out)
        def result(case):
            return json.loads((self.out/case/"summary.json").read_text())
        for case, model in [("budget-150","mobilenet-0.5-224"), ("budget-50","mobilenet-0.25-224")]:
            self.assertEqual(result(case)["checks"]["choice"]["value"]["selected"], model)
        for case in ["budget-20", "device-latency", "no-preference"]:
            self.assertEqual(result(case)["engine"]["status"], "partial")
