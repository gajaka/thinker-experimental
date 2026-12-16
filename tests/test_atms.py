"""Finite-context oracle and boundary tests for conditional ATMS support."""
from itertools import combinations
import copy
import json
import random
import unittest

from thinker.atms import ATMS, Justification, Node, Nogood, Ref, Scope


EVIDENCE = Ref("authored-rule-input", "v1")


def scope(arithmetic="exact_real", domain="cube", checkpoint="v1"):
    return Scope(Ref("test-context", "v1"), Ref(domain, "v1"), Ref(arithmetic, "v1"),
                 (("checkpoint", Ref("network", checkpoint)),))


def node(key, kind="claim", scoped=None, proof_for=()):
    return Node(key, Ref(key, "v1"), scoped or scope(), "Authored statement " + key,
                kind, proof_for)


def rule(key, premises, conclusion, kind="inference", proof=""):
    return Justification(key, tuple(premises), conclusion, EVIDENCE, kind, proof)


def add(model, *nodes):
    for n in nodes:
        model.add_node(n)


def all_subsets(values):
    values = sorted(values)
    for count in range(len(values) + 1):
        for selected in combinations(values, count):
            yield frozenset(selected)


def direct_context_closure(data, active):
    """Ordinary forward chaining in ONE context; never propagates labels."""
    known = set(active)
    changed = True
    while changed:
        changed = False
        for r in data["justifications"]:
            premises = set(r["premises"])
            if r["kind"] == "bridge":
                premises.add(r["proof"])
            if premises <= known and r["conclusion"] not in known:
                known.add(r["conclusion"])
                changed = True
    inconsistent = any(set(n["assumptions"]) <= active for n in data["nogoods"])
    inconsistent |= any(n["key"] in known and n["kind"] == "contradiction"
                        for n in data["nodes"])
    return known, inconsistent


class ATMSTests(unittest.TestCase):
    def test_unsupported_is_distinct_from_unconditional_support(self):
        m = ATMS()
        add(m, node("unknown"), node("fact"))
        m.add_justification(rule("given", (), "fact"))
        s = m.solve()
        self.assertEqual(s.label("unknown"), frozenset())
        self.assertEqual(s.label("fact"), frozenset({frozenset()}))
        self.assertEqual(s.assess("unknown", frozenset()).status, "unsupported")
        self.assertEqual(s.assess("fact", frozenset()).status, "supported")

    def test_alternative_and_joint_premises_are_minimized(self):
        m = ATMS()
        add(m, *(node(x, "assumption") for x in "abc"), node("u"), node("target"))
        for name, premises in [("one", ("a",)), ("two", ("b",)), ("redundant", ("a", "b"))]:
            m.add_justification(rule(name, premises, "u"))
        m.add_justification(rule("joint", ("u", "c"), "target"))
        self.assertEqual(m.solve().label("target"),
                         frozenset({frozenset({"a", "c"}), frozenset({"b", "c"})}))

    def test_nogood_retains_an_independent_support_route_and_old_snapshot(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("b", "assumption"), node("target"))
        m.add_justification(rule("one", ("a",), "target"))
        m.add_justification(rule("two", ("b",), "target"))
        before, history = m.solve(), m.history
        m.add_nogood(Nogood("refute-a", frozenset({"a"}), EVIDENCE,
                            "Authored contradiction control, not a paper refutation"))
        after = m.solve()
        self.assertEqual(after.label("target"), frozenset({frozenset({"b"})}))
        self.assertEqual(after.assess("target", frozenset({"a"})).status, "inconsistent")
        self.assertEqual(after.assess("target", frozenset({"b"})).status, "supported")
        self.assertEqual(before.label("target"), frozenset({frozenset({"a"}), frozenset({"b"})}))
        self.assertEqual(m.history[:len(history)], history)
        with self.assertRaises(TypeError):
            before.labels["target"] = frozenset()

    def test_contradiction_derives_minimal_nogoods(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("b", "assumption"), node("c", "assumption"),
            node("left"), node("right"), node("bottom", "contradiction"))
        m.add_justification(rule("left", ("a",), "left"))
        m.add_justification(rule("right", ("b",), "right"))
        m.add_justification(rule("conflict", ("left", "right"), "bottom"))
        m.add_justification(rule("redundant-conflict", ("a", "b", "c"), "bottom"))
        s = m.solve()
        self.assertEqual(s.nogoods, frozenset({frozenset({"a", "b"})}))
        self.assertEqual(s.assess("left", frozenset({"a", "b"})).status, "inconsistent")
        self.assertEqual(s.assess("left", frozenset({"a"})).status, "supported")

    def test_scope_mismatch_is_not_a_nogood(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("target", scoped=scope(arithmetic="float32")))
        with self.assertRaisesRegex(ValueError, "Cross-scope"):
            m.add_justification(rule("bad-transfer", ("a",), "target"))
        s = m.solve()
        self.assertFalse(s.nogoods)
        self.assertEqual(s.assess("target", frozenset({"a"})).status, "unsupported")

    def test_bridge_without_proof_then_conditional_proof(self):
        m = ATMS()
        real, floating = scope(), scope(arithmetic="float32")
        add(m, node("real-certificate", "assumption", real),
            node("error-bound", "assumption", floating), node("float-certificate", scoped=floating))
        m.add_node(node("transport-proof", "bridge_proof", floating,
                        ("real-certificate", "float-certificate")))
        m.add_justification(rule("transfer", ("real-certificate",), "float-certificate",
                                 "bridge", "transport-proof"))
        active = frozenset({"real-certificate", "error-bound"})
        self.assertEqual(m.solve().assess("float-certificate", active).status, "unsupported")
        m.add_justification(rule("conditional-numerical-argument", ("error-bound",), "transport-proof"))
        s = m.solve()
        self.assertEqual(s.label("float-certificate"), frozenset({active}))
        self.assertEqual(s.assess("float-certificate", active).status, "supported")
        self.assertEqual(s.assess("float-certificate", frozenset({"real-certificate"})).status,
                         "unsupported")
        with self.assertRaisesRegex(ValueError, "only declared assumptions"):
            s.assess("float-certificate", frozenset({"real-certificate", "transport-proof"}))

    def test_proof_cannot_be_reused_for_different_checkpoint_or_domain(self):
        for replacement in [scope(checkpoint="v2"), scope(domain="larger_cube")]:
            with self.subTest(replacement=replacement):
                m = ATMS()
                add(m, node("a", "assumption"), node("original"), node("replacement", scoped=replacement))
                m.add_node(node("p", "bridge_proof", scope(), ("a", "original")))
                with self.assertRaisesRegex(ValueError, "different bridge"):
                    m.add_justification(rule("wrong", ("a",), "replacement", "bridge", "p"))
                self.assertEqual(m.solve().label("replacement"), frozenset())

    def test_composed_bridges_retain_both_proof_assumptions(self):
        m = ATMS()
        first, second, third = scope(), scope(domain="d2"), scope(domain="d3")
        add(m, node("a", "assumption", first), node("b", scoped=second), node("c", scoped=third),
            node("h1", "assumption", second), node("h2", "assumption", third))
        add(m, node("p1", "bridge_proof", second, ("a", "b")),
            node("p2", "bridge_proof", third, ("b", "c")))
        m.add_justification(rule("h1-proof", ("h1",), "p1"))
        m.add_justification(rule("h2-proof", ("h2",), "p2"))
        m.add_justification(rule("first", ("a",), "b", "bridge", "p1"))
        m.add_justification(rule("second", ("b",), "c", "bridge", "p2"))
        self.assertEqual(m.solve().label("c"), frozenset({frozenset({"a", "h1", "h2"})}))

    def test_related_navigation_never_produces_support(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("q"))
        before = m.solve()
        m.add_navigation("reading-link", "a", "q", "Related literature")
        self.assertEqual(m.solve().labels, before.labels)
        self.assertEqual(m.solve().label("q"), frozenset())
        with self.assertRaisesRegex(ValueError, "Navigation"):
            rule("invalid", ("a",), "q", "related")

    def test_cycles_do_not_bootstrap_a_proof(self):
        m = ATMS()
        add(m, node("a"), node("b"))
        m.add_justification(rule("ab", ("a",), "b"))
        m.add_justification(rule("ba", ("b",), "a"))
        self.assertFalse(m.solve().label("a"))

    def test_empty_nogood_marks_the_background_inconsistent(self):
        m = ATMS()
        add(m, node("a", "assumption"))
        m.add_nogood(Nogood("bad-background", frozenset(), EVIDENCE, "Authored control"))
        self.assertEqual(m.solve().assess("a", frozenset()).status, "inconsistent")

    def test_resource_limits_return_unknown_instead_of_false_absence(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("b", "assumption"), node("q"))
        m.add_justification(rule("support", ("a",), "q"))
        for result in [m.solve(max_work=1), m.solve(max_environments=1)]:
            self.assertFalse(result.complete)
            self.assertEqual(result.assess("q", frozenset({"a"})).status, "unknown")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                result.label("q")

    def test_versions_and_collections_cannot_be_silently_overwritten(self):
        m = ATMS()
        m.add_node(node("q"))
        with self.assertRaisesRegex(ValueError, "overwrite"):
            m.add_node(node("q", scoped=scope(checkpoint="v2")))
        with self.assertRaises(ValueError):
            Ref("", "v1")
        with self.assertRaises(ValueError):
            Scope(Ref("c", "v1"), Ref("d", "v1"), Ref("r", "v1"), [])
        with self.assertRaises(ValueError):
            m.solve(max_work=True)

    def test_structured_json_round_trip_keeps_scopes_and_conditional_labels(self):
        m = ATMS()
        add(m, node("a", "assumption"), node("b", scoped=scope(arithmetic="float32")),
            node("h", "assumption", scope(arithmetic="float32")))
        m.add_node(node("p", "bridge_proof", scope(arithmetic="float32"), ("a", "b")))
        m.add_justification(rule("proof", ("h",), "p"))
        m.add_justification(rule("bridge", ("a",), "b", "bridge", "p"))
        m.add_navigation("related", "a", "b", "Reading context only")
        data = json.loads(json.dumps(m.declarations()))
        data["nodes"].reverse()
        restored = ATMS.from_declarations(data)
        self.assertEqual(restored.solve().labels, m.solve().labels)
        self.assertEqual(restored.solve().label("b"), frozenset({frozenset({"a", "h"})}))

    def test_unstructured_conditions_and_forged_bridge_binding_are_not_imported(self):
        with self.assertRaises(ValueError):
            ATMS.from_declarations({"conditions": "exact_real, checkpoint=v1"})
        m = ATMS()
        add(m, node("a", "assumption"), node("b"), node("other", scoped=scope(checkpoint="v2")))
        m.add_node(node("p", "bridge_proof", scope(), ("a", "b")))
        m.add_justification(rule("bridge", ("a",), "b", "bridge", "p"))
        data = json.loads(json.dumps(m.declarations()))
        data["justifications"][0]["conclusion"] = "other"
        with self.assertRaisesRegex(ValueError, "different bridge"):
            ATMS.from_declarations(data)

    def test_duplicate_serialized_definitions_are_rejected(self):
        m = ATMS()
        m.add_node(node("a", "assumption"))
        data = m.declarations()
        data["nodes"].append(copy.deepcopy(data["nodes"][0]))
        with self.assertRaisesRegex(ValueError, "Duplicate node"):
            ATMS.from_declarations(data)

    def test_labels_match_exhaustive_independent_context_closure(self):
        rng = random.Random(20261126)
        for example in range(40):
            with self.subTest(example=example):
                m = ATMS()
                assumptions = ["a" + str(i) for i in range(5)]
                claims = ["q" + str(i) for i in range(4)] + ["bottom"]
                add(m, *(node(a, "assumption") for a in assumptions),
                    *(node(c, "contradiction" if c == "bottom" else "claim") for c in claims))
                for i in range(14):
                    premises = rng.sample(assumptions + claims[:-1], rng.randrange(4))
                    m.add_justification(rule("r" + str(i), premises, rng.choice(claims)))
                for i in range(2):
                    ng = frozenset(rng.sample(assumptions, rng.randrange(1, 4)))
                    m.add_nogood(Nogood("n" + str(i), ng, EVIDENCE, "Generated finite control"))
                data, answer = m.declarations(), m.solve()
                self.assertTrue(answer.complete)
                derived = {n["key"]: set() for n in data["nodes"]}
                for env in all_subsets(assumptions):
                    closure, inconsistent = direct_context_closure(data, env)
                    for key in derived:
                        expected = "inconsistent" if inconsistent else (
                            "supported" if key in closure else "unsupported")
                        self.assertEqual(answer.assess(key, env).status, expected)
                        if not inconsistent and key in closure:
                            derived[key].add(env)
                for key, environments in derived.items():
                    minimal = frozenset(e for e in environments if not any(
                        other < e for other in environments))
                    self.assertEqual(answer.label(key), minimal)


if __name__ == "__main__":
    unittest.main()
