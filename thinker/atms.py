"""Finite assumption-based support, relative to explicitly supplied rules.

This is an ATMS component, not a semantic prover or the research journal.
Evidence references identify the caller's justification; this module does not
certify its meaning. Empty labels mean no derivation in this rule system, not
falsehood. A label containing the empty environment means unconditional support.

Reference: de Kleer, An Assumption-based TMS (1986), sections 4.3 and 4.7-4.9.
"""
from dataclasses import dataclass, fields, is_dataclass
from itertools import product
from types import MappingProxyType


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identifier(value):
    require(isinstance(value, str) and bool(value.strip()) and value == value.strip(),
            "Identifiers and versions must be nonempty, trimmed strings")


@dataclass(frozen=True)
class Ref:
    name: str
    version: str

    def __post_init__(self):
        identifier(self.name)
        identifier(self.version)


@dataclass(frozen=True)
class Scope:
    context: Ref
    domain: Ref
    arithmetic: Ref
    artifacts: tuple = ()  # (role, exact artifact reference) pairs

    def __post_init__(self):
        require(all(isinstance(r, Ref) for r in
                    (self.context, self.domain, self.arithmetic)), "Scope requires versioned references")
        require(type(self.artifacts) is tuple, "Artifact bindings must be an immutable tuple")
        names = []
        for pair in self.artifacts:
            require(type(pair) is tuple and len(pair) == 2 and isinstance(pair[1], Ref),
                    "Invalid artifact binding")
            identifier(pair[0])
            names.append(pair[0])
        require(len(names) == len(set(names)), "Duplicate artifact role")
        require(names == sorted(names), "Artifact roles must have canonical sorted order")


@dataclass(frozen=True)
class Node:
    key: str
    statement: Ref
    scope: Scope
    explanation: str
    kind: str = "claim"  # assumption, claim, bridge_proof, contradiction
    proof_for: tuple = ()  # exact (source node, target node) for a bridge proof

    def __post_init__(self):
        identifier(self.key)
        require(isinstance(self.statement, Ref) and isinstance(self.scope, Scope),
                "Node requires a versioned statement and scope")
        require(isinstance(self.explanation, str) and bool(self.explanation.strip()),
                "Keep a human-readable statement explanation")
        require(self.kind in {"assumption", "claim", "bridge_proof", "contradiction"},
                "Unknown node kind")
        require(type(self.proof_for) is tuple, "Bridge endpoints must be immutable")
        if self.kind == "bridge_proof":
            require(len(self.proof_for) == 2, "Bridge proof must bind exact endpoints")
            for key in self.proof_for:
                identifier(key)
        else:
            require(not self.proof_for, "Only bridge proofs can bind transfer endpoints")


@dataclass(frozen=True)
class Justification:
    key: str
    premises: tuple
    conclusion: str
    evidence: Ref
    kind: str = "inference"
    proof: str = ""

    def __post_init__(self):
        identifier(self.key)
        identifier(self.conclusion)
        require(type(self.premises) is tuple, "Premises must be immutable")
        for key in self.premises:
            identifier(key)
        require(len(set(self.premises)) == len(self.premises), "Duplicate premise")
        require(isinstance(self.evidence, Ref), "Justification needs a versioned evidence reference")
        require(self.kind in {"inference", "bridge"}, "Navigation is not a justification")
        if self.kind == "bridge":
            identifier(self.proof)
            require(len(self.premises) == 1, "A bridge binds one source to one target")
            require(self.proof not in self.premises, "Proof must be separate from the source")
        else:
            require(not self.proof, "Ordinary inference cannot silently carry a transfer")

    @property
    def antecedents(self):
        return self.premises + ((self.proof,) if self.kind == "bridge" else ())


@dataclass(frozen=True)
class Nogood:
    key: str
    assumptions: frozenset
    evidence: Ref
    explanation: str

    def __post_init__(self):
        identifier(self.key)
        require(type(self.assumptions) is frozenset, "Nogood must be an immutable assumption set")
        for key in self.assumptions:
            identifier(key)
        require(isinstance(self.evidence, Ref), "Inconsistency needs an evidence reference")
        require(isinstance(self.explanation, str) and bool(self.explanation.strip()),
                "Explain the asserted inconsistency; a mismatch alone is insufficient")


def ordered(environments):
    return sorted(environments, key=lambda e: (len(e), tuple(sorted(e))))


@dataclass(frozen=True)
class Support:
    status: str  # supported, unsupported, inconsistent, unknown
    environments: tuple = ()
    reason: str = ""


@dataclass(frozen=True)
class Solution:
    revision: int
    complete: bool
    labels: object
    nogoods: frozenset
    assumption_ids: frozenset
    work: int
    reason: str = ""

    def label(self, node):
        require(node in self.labels, "Unknown node")
        require(self.complete, "Label calculation is incomplete: " + self.reason)
        return self.labels[node]

    def assess(self, node, active):
        require(node in self.labels, "Unknown node")
        require(type(active) is frozenset and active <= self.assumption_ids,
                "Active environment must contain only declared assumptions")
        if not self.complete:
            return Support("unknown", reason=self.reason)
        if any(n <= active for n in self.nogoods):
            return Support("inconsistent", reason="Active environment contains a nogood")
        supports = tuple(ordered(e for e in self.labels[node] if e <= active))
        return Support("supported" if supports else "unsupported", supports,
                       "Relative to the supplied justifications and active assumptions")


class _Limit(Exception):
    pass


def _data(value):
    if is_dataclass(value):
        return {f.name: _data(getattr(value, f.name)) for f in fields(value)}
    if isinstance(value, frozenset):
        return [_data(x) for x in sorted(value)]
    if isinstance(value, tuple):
        return [_data(x) for x in value]
    return value


class ATMS:
    """Append-only declarations with immutable calculation snapshots.

    Calling add_justification means the caller supplies that rule as an input
    premise of the support model. A reference is provenance, not proof checking.
    Ordinary rules stay in one exact scope. Cross-scope rules require an explicit
    bridge and a separately supported proof node bound to its exact endpoints.
    """
    def __init__(self):
        self._nodes, self._rules, self._nogoods, self._navigation = {}, {}, {}, {}
        self._history = []

    @property
    def history(self):
        return tuple(self._history)

    def _insert(self, table, value, kind):
        if value.key in table:
            require(table[value.key] == value, "Cannot overwrite an existing identity")
            return
        table[value.key] = value
        self._history.append((kind, value))

    def add_node(self, node):
        require(isinstance(node, Node), "Expected a typed node")
        if node.kind == "bridge_proof":
            source, target = node.proof_for
            require(source in self._nodes and target in self._nodes, "Unknown bridge endpoints")
            require(node.scope == self._nodes[target].scope, "Proof scope differs from target")
        self._insert(self._nodes, node, "node")

    def add_justification(self, rule):
        require(isinstance(rule, Justification), "Expected a typed justification")
        require(all(n in self._nodes for n in (*rule.antecedents, rule.conclusion)),
                "Unknown justification endpoint")
        target = self._nodes[rule.conclusion]
        if rule.kind == "bridge":
            proof = self._nodes[rule.proof]
            require(proof.kind == "bridge_proof" and
                    proof.proof_for == (rule.premises[0], rule.conclusion),
                    "Proof obligation belongs to a different bridge")
            require(proof.scope == target.scope, "Bridge proof target scope differs")
        else:
            require(all(self._nodes[n].scope == target.scope for n in rule.premises),
                    "Cross-scope inference requires an explicit bridge")
        require(target.kind != "assumption", "Primitive assumptions cannot have derived support")
        self._insert(self._rules, rule, "justification")

    def add_nogood(self, nogood):
        require(isinstance(nogood, Nogood), "Expected a typed nogood")
        require(all(n in self._nodes and self._nodes[n].kind == "assumption"
                    for n in nogood.assumptions), "Nogood mentions an undeclared assumption")
        self._insert(self._nogoods, nogood, "nogood")

    def add_navigation(self, key, source, target, explanation, role="related"):
        identifier(key)
        require(source in self._nodes and target in self._nodes, "Unknown navigation endpoint")
        require(role in {"related", "prerequisite"}, "Navigation role must not assert an inference")
        require(isinstance(explanation, str) and bool(explanation.strip()), "Missing navigation reason")
        value = (source, target, role, explanation)
        if key in self._navigation:
            require(self._navigation[key] == value, "Cannot overwrite navigation identity")
            return
        self._navigation[key] = value
        self._history.append(("navigation", (key, *value)))

    def declarations(self):
        return {"schema": "thinker-atms-support/v1",
                "nodes": [_data(n) for n in self._nodes.values()],
                "justifications": [_data(j) for j in self._rules.values()],
                "nogoods": [_data(n) for n in self._nogoods.values()],
                "navigation": [{"id": k, "source": v[0], "target": v[1],
                                "role": v[2], "explanation": v[3]}
                               for k, v in self._navigation.items()],
                "scope": "Declared support model; evidence meaning is not checked here"}

    @classmethod
    def from_declarations(cls, data):
        """Load structured, already interpreted inputs; never parse prose.

        Loading is a structural check, not semantic admission or proof checking.
        Bridge-proof nodes can occur before their endpoints in the input list.
        """
        require(isinstance(data, dict) and data.get("schema") == "thinker-atms-support/v1",
                "Unknown support schema")
        require(set(data) == {"schema", "nodes", "justifications", "nogoods", "navigation", "scope"},
                "Unexpected or missing support fields")
        require(all(type(data[k]) is list for k in
                    ("nodes", "justifications", "nogoods", "navigation")), "Invalid support arrays")

        def ref(value):
            require(isinstance(value, dict) and set(value) == {"name", "version"},
                    "Expected an exact versioned reference")
            return Ref(**value)

        def scoped(value):
            require(isinstance(value, dict) and set(value) ==
                    {"context", "domain", "arithmetic", "artifacts"}, "Invalid scope fields")
            require(type(value["artifacts"]) is list and all(
                type(pair) is list and len(pair) == 2 for pair in value["artifacts"]),
                "Invalid artifact bindings")
            return Scope(ref(value["context"]), ref(value["domain"]), ref(value["arithmetic"]),
                         tuple((role, ref(r)) for role, r in value["artifacts"]))

        model = cls()
        pending = []
        keys = set()
        for row in data["nodes"]:
            require(isinstance(row, dict) and set(row) ==
                    {"key", "statement", "scope", "explanation", "kind", "proof_for"},
                    "Invalid node fields")
            require(type(row["proof_for"]) is list, "Invalid bridge endpoint bindings")
            n = Node(row["key"], ref(row["statement"]), scoped(row["scope"]),
                     row["explanation"], row["kind"], tuple(row["proof_for"]))
            require(n.key not in keys, "Duplicate node declaration")
            keys.add(n.key)
            if n.kind == "bridge_proof":
                pending.append(n)
            else:
                model.add_node(n)
        while pending:
            ready = [n for n in pending if all(k in model._nodes for k in n.proof_for)]
            require(bool(ready), "Unknown or cyclic bridge endpoint bindings")
            for n in ready:
                model.add_node(n)
            pending = [n for n in pending if n not in ready]
        for row in data["justifications"]:
            require(isinstance(row, dict) and set(row) ==
                    {"key", "premises", "conclusion", "evidence", "kind", "proof"} and
                    type(row["premises"]) is list, "Invalid justification fields")
            justification = Justification(row["key"], tuple(row["premises"]),
                row["conclusion"], ref(row["evidence"]), row["kind"], row["proof"])
            require(justification.key not in model._rules, "Duplicate justification declaration")
            model.add_justification(justification)
        for row in data["nogoods"]:
            require(isinstance(row, dict) and set(row) ==
                    {"key", "assumptions", "evidence", "explanation"} and
                    type(row["assumptions"]) is list, "Invalid nogood fields")
            require(row["key"] not in model._nogoods, "Duplicate nogood declaration")
            require(len(row["assumptions"]) == len(set(row["assumptions"])), "Duplicate assumption")
            model.add_nogood(Nogood(row["key"], frozenset(row["assumptions"]),
                                    ref(row["evidence"]), row["explanation"]))
        for row in data["navigation"]:
            require(isinstance(row, dict) and set(row) ==
                    {"id", "source", "target", "role", "explanation"}, "Invalid navigation fields")
            require(row["id"] not in model._navigation, "Duplicate navigation declaration")
            model.add_navigation(row["id"], row["source"], row["target"],
                                 row["explanation"], row["role"])
        return model

    def solve(self, max_environments=10000, max_work=100000):
        require(type(max_environments) is int and max_environments > 0 and
                type(max_work) is int and max_work > 0, "Limits must be positive integers")
        labels = {n: set() for n in self._nodes}
        nogoods = set()
        work = 0

        def tick():
            nonlocal work
            work += 1
            if work > max_work:
                raise _Limit("Rule/candidate work budget reached")

        def size_check():
            if len(nogoods) + sum(map(len, labels.values())) > max_environments:
                raise _Limit("Stored environment budget reached")

        def minimal_add(collection, env):
            if any(old <= env for old in collection):
                return False
            collection.difference_update(old for old in tuple(collection) if env < old)
            collection.add(env)
            size_check()
            return True

        def blocked(env):
            return any(n <= env for n in nogoods)

        def prune():
            for values in labels.values():
                values.difference_update(e for e in tuple(values) if blocked(e))

        complete, reason = True, ""
        try:
            for n in self._nogoods.values():
                tick()
                minimal_add(nogoods, n.assumptions)
            for key, node in self._nodes.items():
                tick()
                env = frozenset({key})
                if node.kind == "assumption" and not blocked(env):
                    minimal_add(labels[key], env)
            changed = True
            while changed:
                changed = False
                for rule in self._rules.values():
                    tick()
                    inputs = [tuple(ordered(labels[n])) for n in rule.antecedents]
                    for parts in product(*inputs):
                        tick()
                        env = frozenset().union(*parts)
                        if blocked(env):
                            continue
                        if self._nodes[rule.conclusion].kind == "contradiction":
                            if minimal_add(nogoods, env):
                                prune()
                                changed = True
                        elif minimal_add(labels[rule.conclusion], env):
                            changed = True
        except _Limit as error:
            complete, reason = False, str(error)
        return Solution(len(self._history), complete,
                        MappingProxyType({n: frozenset(v) for n, v in labels.items()}),
                        frozenset(nogoods),
                        frozenset(n for n, v in self._nodes.items() if v.kind == "assumption"),
                        work, reason)
