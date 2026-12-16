import Std

namespace Thinker

universe u v

/-- A precise question is an answer type together with an acceptance predicate.
Natural-language meaning must be connected to this predicate separately. -/
structure Question (A : Type u) where
  accepts : A → Prop

variable {A : Type u}

def Solution (q : Question A) := {a : A // q.accepts a}

def HasAnswer (q : Question A) : Prop := ∃ a, q.accepts a

def NoAnswer (q : Question A) : Prop := ¬ HasAnswer q

theorem solution_sound {q : Question A} (s : Solution q) : q.accepts s.val :=
  s.property

theorem hasAnswer_of_solution {q : Question A} (s : Solution q) : HasAnswer q :=
  ⟨s.val, s.property⟩

/-- Same adequate answers, for a fixed answer type. This is not string equality. -/
def SameAnswers (q r : Question A) : Prop := ∀ a, q.accepts a ↔ r.accepts a

theorem sameAnswers_equivalence : Equivalence (SameAnswers (A := A)) := by
  constructor
  · intro q a
    exact Iff.rfl
  · intro q r h a
    exact (h a).symm
  · intro q r s hqr hrs a
    exact (hqr a).trans (hrs a)

/-- A uniform answer must satisfy the specification in every allowed world. -/
def under {W : Type v} (domain : W → Prop) (spec : W → A → Prop) : Question A :=
  ⟨fun a => ∀ w, domain w → spec w a⟩

/-- Here the answer itself supplies a world/witness satisfying the requirements. -/
def witnessQuestion (domain property : A → Prop) : Question A :=
  ⟨fun a => domain a ∧ property a⟩

end Thinker
