import Std

namespace Thinker.QuestionGrowth

/- The mathematical schema used by the finite Python experiment. These are
   theorems about integer-valued functions, not verification of Python,
   candidate generation, scheduling, or the evidence-file parser. -/

def Nonnegative {D : Type} (a : D → Int) : Prop := ∀ i, 0 ≤ a i
def EqualValues {D : Type} (a b : D → Int) : Prop := ∀ i, a i = b i
def Dominates {D : Type} (a b : D → Int) : Prop := ∀ i, a i ≤ b i

theorem equality_implies_dominance {D : Type} (a b : D → Int)
    (h : EqualValues a b) : Dominates a b := by
  intro i
  have hi := h i
  omega

theorem dominance_transfers_nonnegative {D : Type} (a b : D → Int)
    (ha : Nonnegative a) (h : Dominates a b) : Nonnegative b := by
  intro i
  have hai := ha i
  have hi := h i
  omega

theorem equality_counterexample_refutes {D : Type} (a b : D → Int)
    (i : D) (h : a i ≠ b i) : ¬ EqualValues a b := by
  intro all
  exact h (all i)

theorem dominance_counterexample_refutes {D : Type} (a b : D → Int)
    (i : D) (h : b i < a i) : ¬ Dominates a b := by
  intro all
  have hi := all i
  omega

theorem equality_is_not_necessary :
    ∃ a b : Unit → Int, Nonnegative a ∧ Dominates a b ∧ Nonnegative b ∧ ¬ EqualValues a b := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp; omega
  · intro i; dsimp; omega
  · intro i; dsimp; omega
  · intro h
    have impossible := h ()
    contradiction

theorem dominance_is_not_necessary :
    ∃ a b : Unit → Int, Nonnegative a ∧ Nonnegative b ∧ ¬ Dominates a b := by
  refine ⟨fun _ => 2, fun _ => 1, ?_, ?_, ?_⟩
  · intro i; dsimp; omega
  · intro i; dsimp; omega
  · intro h
    have impossible : (2 : Int) ≤ 1 := h ()
    omega

theorem upper_bound_does_not_transfer :
    ∃ a b : Unit → Int, Nonnegative a ∧ Dominates b a ∧ ¬ Nonnegative b := by
  refine ⟨fun _ => 0, fun _ => -1, ?_, ?_, ?_⟩
  · intro i; dsimp; omega
  · intro i; dsimp; omega
  · intro h
    have impossible : (0 : Int) ≤ -1 := h ()
    omega

theorem inequality_does_not_transfer :
    ∃ a b : Unit → Int, Nonnegative a ∧ ¬ EqualValues a b ∧ ¬ Nonnegative b := by
  refine ⟨fun _ => 0, fun _ => -1, ?_, ?_, ?_⟩
  · intro i; dsimp; omega
  · intro h
    have impossible : (0 : Int) = -1 := h ()
    contradiction
  · intro h
    have impossible : (0 : Int) ≤ -1 := h ()
    omega

theorem one_positive_pair_does_not_prove_dominance :
    ∃ a b : Bool → Int, (a false < b false) ∧ ¬ EqualValues a b ∧ ¬ Dominates a b := by
  refine ⟨fun _ => 0, fun i => if i then -1 else 1, ?_, ?_, ?_⟩
  · decide
  · intro h
    have impossible : (0 : Int) = 1 := h false
    contradiction
  · intro h
    have impossible : (0 : Int) ≤ -1 := h true
    omega

end Thinker.QuestionGrowth
