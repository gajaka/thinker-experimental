import ThinkerLean.QuestionAlgebra

namespace Thinker.FiniteInformation

universe u v w
variable {W : Type u} {A : Type v} {B : Type w}

/-- Exhaustive, executable comparison on exactly the listed worlds.
Duplicates do not change its logical meaning. An empty list is vacuous. -/
def determines [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) : Bool :=
  worlds.all fun x => worlds.all fun y => decide (q x = q y → r x = r y)

theorem determines_correct [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) :
    determines worlds q r = true ↔
      Information.Determines (fun x => x ∈ worlds) q r := by
  simp only [determines, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x y hx hy eq
    exact h x hx y hy eq
  · intro h x hx y hy eq
    exact h x y hx hy eq

/-- A check on a declared context needs evidence that the enumeration is exact. -/
theorem determines_correct_for_context [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) (C : W → Prop)
    (exactDomain : ∀ x, x ∈ worlds ↔ C x) :
    determines worlds q r = true ↔ Information.Determines C q r := by
  rw [determines_correct]
  constructor
  · intro h x y hx hy eq
    exact h x y ((exactDomain x).mpr hx) ((exactDomain y).mpr hy) eq
  · intro h x y hx hy eq
    exact h x y ((exactDomain x).mp hx) ((exactDomain y).mp hy) eq

theorem determines_partition_correct [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) :
    determines worlds q r = true ↔
      QuestionAlgebra.Refines (QuestionAlgebra.inContext (fun x => x ∈ worlds) q)
        (QuestionAlgebra.inContext (fun x => x ∈ worlds) r) :=
  (determines_correct worlds q r).trans QuestionAlgebra.refines_inContext_iff.symm

def newDistinction [DecidableEq A] [DecidableEq B]
    (worlds : List W) (known : W → A) (q : W → B) : Bool :=
  !(determines worlds known q)

theorem newDistinction_correct [DecidableEq A] [DecidableEq B]
    (worlds : List W) (known : W → A) (q : W → B) :
    newDistinction worlds known q = true ↔
      Information.NewDistinction (fun x => x ∈ worlds) known q := by
  rw [Information.newDistinction_iff_not_determined, ← determines_correct]
  simp [newDistinction]

inductive Comparison where
  | sameInformation
  | leftStrictlyRefines
  | rightStrictlyRefines
  | incomparable
  deriving DecidableEq, Repr

/-- Operational entrypoint: reject an empty context instead of classifying it. -/
def compare [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) : Option Comparison :=
  if worlds.isEmpty then none
  else if determines worlds q r then
    if determines worlds r q then some .sameInformation else some .leftStrictlyRefines
  else if determines worlds r q then some .rightStrictlyRefines else some .incomparable

abbrev Meaning (C : W → Prop) (q : W → A) (r : W → B) : Comparison → Prop
  | .sameInformation => Information.SameInformation C q r
  | .leftStrictlyRefines => Information.Determines C q r ∧ ¬ Information.Determines C r q
  | .rightStrictlyRefines => Information.Determines C r q ∧ ¬ Information.Determines C q r
  | .incomparable => ¬ Information.Determines C q r ∧ ¬ Information.Determines C r q

theorem compare_none_iff [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) :
    compare worlds q r = none ↔ worlds = [] := by
  simp only [compare]
  split
  · simp_all
  · split <;> split <;> simp_all

/-- Both soundness and completeness of every returned classification. -/
theorem compare_correct [DecidableEq A] [DecidableEq B]
    (worlds : List W) (q : W → A) (r : W → B) (result : Comparison) :
    compare worlds q r = some result ↔
      worlds ≠ [] ∧ Meaning (fun x => x ∈ worlds) q r result := by
  cases result <;>
    simp only [Meaning, Information.SameInformation, ← determines_correct, compare] <;>
    split <;> simp_all <;> split <;> split <;> simp_all

abbrev worlds : List (Fin 4) := [0, 1, 2, 3]
abbrev power (w : Fin 4) := decide (w.val ≥ 2)
abbrev clock (w : Fin 4) := w.val % 2 == 1

def checks : List (String × Bool) :=
  [ ("verified checker: independent questions are incomparable",
      compare worlds power clock == some .incomparable)
  , ("verified checker: joint answers strictly refine power",
      compare worlds (fun w => (power w, clock w)) power == some .leftStrictlyRefines)
  , ("verified checker: answer relabeling preserves information",
      compare worlds power (fun w => !(power w)) == some .sameInformation)
  , ("verified checker: new distinction has a witness in the declared domain",
      newDistinction worlds power clock)
  , ("verified checker: empty context is refused",
      compare ([] : List (Fin 4)) power clock == none) ]

end Thinker.FiniteInformation
