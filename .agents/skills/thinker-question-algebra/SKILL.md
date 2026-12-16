---
name: thinker-question-algebra
description: "Specify operations on structured questions and inspect proposed reductions of question graphs. Use the proved partition laws for explicit answer-map models; state separate obligations for broader question semantics."
---

# Describe question operations

Read the proposed operation, input questions and the task the result must support. Use question records and the working definitions in the concept map.

For deterministic answer maps on a declared context, read the
proved information algebra and
finite procedure.
The partition layer has checked bounded-lattice laws, reconstruction and an
executable comparator with a correctness theorem. It is not generally
distributive. Context restriction preserves joint information but need not
preserve common information. Apply only the laws whose hypotheses match the
current model; keep the context and proof references with the result.

For a retained view and future updates, use the
question-domain and subalgebra layer.
Separate the sublattice of answerable information questions from the Boolean
subalgebra of predicate queries. Require both query membership and stability
under each permitted operation; stability does not mean truth is unchanged.
If the domain is restricted, establish that operations preserve it. Use
same-view/different-successor witnesses to reject insufficient views. A stable
hull is an exact mathematical extension, but may retain the whole state and
has no general compact or efficient implementation guarantee here.
For adaptive execution, also check that the action selector factors through
the view, or prove compatibility of the combined transition. Individually
stable operations do not justify a policy that reads forgotten information.

## Operations

- `specify_operation`: state the input and output types, contexts, preconditions, transformation and interpretation. Determine whether the operation is partial. Separate a chosen definition from proposed laws such as associativity, idempotence or answer equivalence. Create explicit obligations for any laws the investigation needs; do not claim them from the word algebra.
- `reduce_view`: state what a smaller representation retains and omits, which questions it must still answer and which later operations it must support. For display-only collapsing, retain IDs and a path to every hidden premise, child and source. For semantic reduction, specify reconstruction or answer-transfer obligations and search for distinctions the projection would erase. Report open obligations when preservation is unproved.

## Return

Return an operation specification or reduction proposal, its domain, retained distinctions, preservation requirements, examples/candidate counterexamples and current support status. A view can be a separate artifact linked to the full graph; do not delete the source questions. Include the selected receipt and four assessments.

Preserve subtle differences that affect answers: quantifiers, domain, assumptions, direction of implication, shared subquestions and whether premises are joint. A shorter narrative is not evidence of semantic equivalence. A reduced graph that answers today's inquiry may lack information required by a later update.

This skill proposes and analyzes mathematical structure. Its invocation does
not check a proof. Cite the applicable theorem and actual checker evidence;
record unmatched hypotheses as open obligations. Do not identify question
artifacts merely because their information partitions agree, or claim that a
partition reduction preserves evidence, cost or future graph operations.
