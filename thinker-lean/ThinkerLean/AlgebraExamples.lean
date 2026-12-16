import ThinkerLean.QuestionAlgebra

namespace Thinker.AlgebraExamples
open QuestionAlgebra

variable {W : Type}

abbrev World := Fin 3
def p : Partition World := kernel (fun x : World => x.val == 2)
def q : Partition World := kernel (fun x : World => x.val == 0)
def r : Partition World := kernel (fun x : World => x.val == 1)

theorem three_world_cases (x : World) : x = 0 ∨ x = 1 ∨ x = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) x

theorem common_coarsest_of_connected (a b : Partition W) (center : W)
    (connected : ∀ x, Chain a b x center) : common a b = coarsest := by
  apply partition_ext
  intro x y
  exact ⟨fun _ => trivial, fun _ => Chain.trans (connected x) (Chain.symm (connected y))⟩

theorem pq_common : common p q = coarsest := by
  apply common_coarsest_of_connected p q 0
  intro x
  rcases three_world_cases x with h | h | h
  · subst x; exact Chain.refl _
  · subst x; exact Chain.left (by simp [p, kernel] : p.same 1 0)
  · subst x
    exact Chain.trans (Chain.right (by simp [q, kernel] : q.same 2 1)) (Chain.left (by simp [p, kernel] : p.same 1 0))

theorem pr_common : common p r = coarsest := by
  apply common_coarsest_of_connected p r 0
  intro x
  rcases three_world_cases x with h | h | h
  · subst x; exact Chain.refl _
  · subst x; exact Chain.left (by simp [p, kernel] : p.same 1 0)
  · subst x; exact Chain.right (by simp [r, kernel] : r.same 2 0)

theorem qr_joint : joint q r = finest := by
  apply partition_ext
  exact (by decide : ∀ x y : World,
    ((x.val == 0) = (y.val == 0) ∧ (x.val == 1) = (y.val == 1)) ↔ x = y)

theorem p_not_coarsest : p ≠ coarsest := by
  intro eq
  have invalid : p.same 0 2 := by rw [eq]; trivial
  change false = true at invalid
  contradiction

/-- Partition information is a bounded lattice, but not in general distributive. -/
theorem distributivity_fails :
    common p (joint q r) ≠ joint (common p q) (common p r) := by
  rw [qr_joint, common_finest, pq_common, pr_common, joint_coarsest]
  exact p_not_coarsest

/-- Restrict the possible worlds to {0,2}; world 1 is no longer available as a bridge. -/
def pick (b : Bool) : World := if b then 2 else 0

theorem restricted_p : pullback pick p = finest := by
  apply partition_ext
  intro x y
  change ((pick x).val == 2) = ((pick y).val == 2) ↔ x = y
  cases x <;> cases y <;> decide

theorem restricted_q : pullback pick q = finest := by
  apply partition_ext
  intro x y
  change ((pick x).val == 0) = ((pick y).val == 0) ↔ x = y
  cases x <;> cases y <;> decide

theorem restriction_does_not_preserve_common :
    pullback pick (common p q) ≠ common (pullback pick p) (pullback pick q) := by
  rw [pq_common, restricted_p, restricted_q, common_finest]
  intro eq
  have invalid : (finest : Partition Bool).same false true := by
    rw [← eq]
    trivial
  change false = true at invalid
  contradiction

/-- Using union without its equivalence closure is not a lawful partition. -/
theorem raw_union_is_not_transitive :
    ¬ (∀ x y z : World, (p.same x y ∨ q.same x y) →
      (p.same y z ∨ q.same y z) → (p.same x z ∨ q.same x z)) := by
  intro transitive
  have invalid := transitive 0 1 2 (Or.inl (by simp [p, kernel] : p.same 0 1))
    (Or.inr (by simp [q, kernel] : q.same 1 2))
  change (false = true ∨ true = false) at invalid
  rcases invalid with h | h <;> contradiction

end Thinker.AlgebraExamples
