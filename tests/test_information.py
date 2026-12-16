"""Behavioral checks against independent finite partition/set definitions."""
import copy
import importlib.util
import itertools
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "question_information", ROOT / ".agents/skills/thinker-question/scripts/question_analysis.py")
info = importlib.util.module_from_spec(spec)
spec.loader.exec_module(info)


class InformationTests(unittest.TestCase):
    def setUp(self):
        self.model = info.validate(json.loads(
            (ROOT / "examples/question_information/model.json").read_text()))

    def test_answer_relabeling_preserves_information_without_merging_records(self):
        saved = copy.deepcopy(self.model)
        self.assertEqual(info.compare(self.model, "all", ["power"], ["power_renamed"])
                         ["relation"], "same_information")
        self.assertEqual(self.model, saved)

    def test_composite_is_strictly_more_informative_than_each_child(self):
        result = info.compare(self.model, "all", ["power", "clock"], ["power"])
        self.assertEqual(result["relation"], "left_strictly_refines_right")
        self.assertIsNotNone(result["right_to_left_obstruction"])

    def test_incomparable_questions_have_counterexamples_in_both_directions(self):
        result = info.compare(self.model, "all", ["power"], ["clock"])
        self.assertEqual(result["relation"], "incomparable")
        for key in ["left_to_right_obstruction", "right_to_left_obstruction"]:
            self.assertEqual(len(result[key]["worlds"]), 2)

    def test_equivalence_can_depend_on_assumptions(self):
        self.assertEqual(info.compare(self.model, "power_present", ["clock"], ["boot"])
                         ["relation"], "same_information")
        self.assertEqual(info.compare(self.model, "all", ["clock"], ["boot"])
                         ["relation"], "incomparable")

    def test_useful_question_can_leave_some_branches_unresolved(self):
        result = info.assess(self.model, "all", [], ["power"], "boot")
        self.assertTrue(result["possible_goal_progress"])
        self.assertFalse(result["goal_determined_after"])
        self.assertEqual(result["branches"][0]["goal_after"], ["no"])
        self.assertEqual(result["branches"][1]["goal_after"], ["no", "yes"])

    def test_new_information_need_not_help_current_goal(self):
        result = info.assess(self.model, "power_absent", [], ["clock"], "boot")
        self.assertTrue(result["informationally_new"])
        self.assertFalse(result["possible_goal_progress"])
        self.assertEqual(result["goal_effect"], "already_settled")

    def test_existing_information_removes_informational_novelty(self):
        result = info.assess(self.model, "all", ["power"], ["power_renamed"], "boot")
        self.assertFalse(result["informationally_new"])
        self.assertFalse(result["possible_goal_progress"])

    def test_questions_without_individual_progress_may_jointly_settle_goal(self):
        for question in ["power", "clock"]:
            result = info.assess(self.model, "all", [], [question], "xor")
            self.assertTrue(result["informationally_new"])
            self.assertEqual(result["goal_effect"], "no_immediate_goal_narrowing")
        joint = info.assess(self.model, "all", [], ["power", "clock"], "xor")
        self.assertEqual(joint["goal_effect"], "settles_goal")

    def test_empty_context_cannot_be_reported_as_redundancy(self):
        with self.assertRaisesRegex(ValueError, "Empty context"):
            info.assess(self.model, "inconsistent", [], ["clock"], "boot")

    def test_incomplete_map_unknown_refs_and_duplicate_worlds_are_rejected(self):
        broken = copy.deepcopy(self.model)
        del broken["questions"]["clock"]["answers"]["off_stopped"]
        with self.assertRaisesRegex(ValueError, "cover exactly"):
            info.validate(broken)
        with self.assertRaisesRegex(ValueError, "known IDs"):
            info.assess(self.model, "all", [], ["missing"], "boot")
        broken = copy.deepcopy(self.model)
        broken["worlds"].append(broken["worlds"][0])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            info.validate(broken)

    def test_all_boolean_maps_on_four_worlds_against_set_semantics(self):
        worlds = ["0", "1", "2", "3"]
        tables = list(itertools.product(["0", "1"], repeat=4))
        model = dict(worlds=worlds, contexts={"all": worlds}, questions={
            str(i): dict(meaning="Boolean table", answers=dict(zip(worlds, values)))
            for i, values in enumerate(tables)})
        info.validate(model)
        # 16^3 combinations of known information, candidate question and goal.
        for k, q, g in itertools.product(range(16), repeat=3):
            result = info.assess(model, "all", [str(k)], [str(q)], str(g))
            old = [{tables[g][j] for j in range(4) if tables[k][j] == tables[k][i]}
                   for i in range(4)]
            new = [{tables[g][j] for j in range(4)
                    if (tables[k][j], tables[q][j]) == (tables[k][i], tables[q][i])}
                   for i in range(4)]
            expected_new = any(tables[k][i] == tables[k][j] and tables[q][i] != tables[q][j]
                               for i in range(4) for j in range(4))
            self.assertEqual(result["informationally_new"], expected_new)
            self.assertEqual(result["goal_determined_after"], all(len(s) == 1 for s in new))
            self.assertEqual(result["possible_goal_progress"], any(n < o for n, o in zip(new, old)))
            self.assertTrue(all(n <= o for n, o in zip(new, old)))
            if result["possible_goal_progress"]:
                self.assertTrue(result["informationally_new"])


if __name__ == "__main__":
    unittest.main()
