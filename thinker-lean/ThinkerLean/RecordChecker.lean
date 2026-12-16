import ThinkerLean.Core

namespace Thinker

inductive WorkStatus where
  | candidate | active | blocked | deferred | retired
  deriving DecidableEq, Repr

inductive Interest where
  | unknown | high | medium | low
  deriving DecidableEq, Repr

inductive AnswerStatus where
  | unanswered | partialAnswer | answered | answeredYes | answeredNo | answeredConditional
  deriving DecidableEq, Repr

def AnswerStatus.resolved : AnswerStatus → Bool
  | .unanswered | .partialAnswer => false
  | .answered | .answeredYes | .answeredNo | .answeredConditional => true

inductive CompositionMode where
  | leaf | all | any | custom
  deriving DecidableEq, Repr

/-- The completion fragment of the Python protocol, not its semantic review. -/
def completionAllowed (parent : AnswerStatus) (mode : CompositionMode)
    (children : List AnswerStatus) : Bool :=
  if parent.resolved then
    match mode with
    | .all => children.all AnswerStatus.resolved
    | .any => children.any AnswerStatus.resolved
    | .leaf | .custom => true
  else true

theorem all_completion_iff (parent : AnswerStatus) (children : List AnswerStatus)
    (h : parent.resolved = true) :
    completionAllowed parent .all children = true ↔
      ∀ child ∈ children, child.resolved = true := by
  simp [completionAllowed, h]

theorem any_completion_iff (parent : AnswerStatus) (children : List AnswerStatus)
    (h : parent.resolved = true) :
    completionAllowed parent .any children = true ↔
      ∃ child ∈ children, child.resolved = true := by
  simp [completionAllowed, h]

theorem unresolved_child_blocks_all (parent : AnswerStatus) (children : List AnswerStatus)
    (hparent : parent.resolved = true) (child : AnswerStatus)
    (hmem : child ∈ children) (hchild : child.resolved = false) :
    completionAllowed parent .all children = false := by
  cases h : completionAllowed parent .all children with
  | false => rfl
  | true =>
    have hc := (all_completion_iff parent children hparent).mp h child hmem
    rw [hchild] at hc
    contradiction

theorem generic_answer_obeys_all (children : List AnswerStatus) :
    completionAllowed .answered .all children = true ↔
      ∀ child ∈ children, child.resolved = true :=
  all_completion_iff .answered children rfl

structure Review where
  question : Bool
  assumptions : Bool
  insight : Bool
  justification : Bool
  deriving Repr

def Review.admitted (r : Review) : Bool :=
  r.question && r.assumptions && r.insight && r.justification

theorem review_admitted_iff (r : Review) :
    r.admitted = true ↔ r.question = true ∧ r.assumptions = true ∧
      r.insight = true ∧ r.justification = true := by
  simp [Review.admitted, Bool.and_eq_true, and_assoc]

def gate (before after : Review) : Bool := before.admitted && after.admitted

theorem gate_requires_both_reviews (before after : Review) :
    gate before after = true ↔ before.admitted = true ∧ after.admitted = true := by
  simp [gate, Bool.and_eq_true]

end Thinker
