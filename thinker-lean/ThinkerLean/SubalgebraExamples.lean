import ThinkerLean.QuestionSubalgebra
import ThinkerLean.FiniteInformation

namespace Thinker.SubalgebraExamples
open QuestionAlgebra QuestionSubalgebra

universe u v
variable {W : Type u} {A : Type v}

/-- Complete enumeration connects the finite checker to dynamic subalgebra stability. -/
theorem finite_stability_check_correct [DecidableEq A] (worlds : List W)
    (complete : ∀ x, x ∈ worlds) (view : W → A) (T : W → W) :
    FiniteInformation.determines worlds view (fun x => view (T x)) = true ↔
      Stable (questions (kernel view)) T := by
  rw [FiniteInformation.determines_correct, stable_iff_compatible]
  constructor
  · intro h x y same
    exact h x y (complete x) (complete y) same
  · intro h x y _ _ same
    exact h x y same

/-- Four explicitly modeled bit states, not a processor execution specification. -/
abbrev World := Fin 4
abbrev allWorlds : List World := [0, 1, 2, 3]
abbrev power (x : World) : Bool := decide (x.val ≥ 2)
abbrev clock (x : World) : Bool := x.val % 2 == 1
abbrev powered (x : World) : Prop := power x = true
abbrev ticking (x : World) : Prop := clock x = true
def retained : Partition World := kernel power
def B : PredicateSubalgebra World := questions retained

abbrev flipPower (x : World) : World := ⟨(x.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
abbrev flipClock (x : World) : World :=
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else 2
abbrev swap (x : World) : World :=
  if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 1 else 3

theorem all_worlds_enumerated : ∀ x : World, x ∈ allWorlds := by decide

theorem power_question_available : B.contains powered := by
  intro x y same
  change power x = power y at same
  change (power x = true) = (power y = true)
  rw [same]

theorem clock_question_unavailable : ¬ B.contains ticking := by
  intro h
  have impossible := h 0 1 (by rfl)
  change (false = true) = (true = true) at impossible
  exact Bool.false_ne_true (Eq.mpr impossible rfl)

theorem retained_is_proper : ∃ f : World → Prop, ¬ B.contains f :=
  ⟨ticking, clock_question_unavailable⟩

theorem flip_power_stable : Stable B flipPower := by
  apply (stable_iff_compatible retained flipPower).mpr
  exact (by decide : ∀ x y : World, power x = power y → power (flipPower x) = power (flipPower y))

theorem flip_power_not_fixed : ¬ Fixed B flipPower := by
  intro h
  have impossible := congrFun (h powered power_question_available) 0
  change (true = true) = (false = true) at impossible
  exact Bool.false_ne_true (Eq.mp impossible rfl)

theorem flip_clock_fixed : Fixed B flipClock := by
  apply (fixed_iff_same_class retained flipClock).mpr
  exact (by decide : ∀ x : World, power (flipClock x) = power x)

theorem swap_obstruction : power (0 : World) = power 1 ∧
    power (swap 0) ≠ power (swap 1) := by decide

theorem swap_not_stable : ¬ Stable B swap := by
  intro h
  exact swap_obstruction.2 ((stable_iff_compatible retained swap).mp h 0 1 swap_obstruction.1)

theorem swap_has_no_reduced_step :
    ¬ ∃ reduced : Quotient (asSetoid retained) → Quotient (asSetoid retained),
      ∀ x, reduced (label retained x) = label retained (swap x) :=
  fun h => swap_not_stable ((stable_iff_reduced_step retained swap).mpr h)

def allowed : Bool → World → World := fun choice => if choice then flipPower else flipClock

theorem allowed_stable : ∀ choice, Stable B (allowed choice) := by
  intro choice
  cases choice
  · exact fixed_implies_stable flip_clock_fixed
  · exact flip_power_stable

theorem all_allowed_sequences_preserve_answerability (word : List Bool)
    (f : World → Prop) (hf : B.contains f) {x y : World} (same : power x = power y) :
    f (run allowed word x) ↔ f (run allowed word y) :=
  answers_after_run retained allowed allowed_stable word f hf same

def policyOps : Bool → World → World := fun b => if b then flipPower else id

theorem policy_operations_stable : ∀ b, Stable B (policyOps b) := by
  intro b
  cases b
  · exact fun _ hf => hf
  · exact flip_power_stable

theorem visible_policy_stable : Stable B (fun x => policyOps (power x) x) :=
  stable_selected_step retained policyOps policy_operations_stable power (refines_refl retained)

/-- Safe individual operations do not justify a policy that reads a forgotten bit. -/
theorem hidden_policy_not_stable : ¬ Stable B (fun x => policyOps (clock x) x) := by
  intro h
  have impossible := (stable_iff_compatible retained _).mp h 0 1 (by rfl)
  change false = true at impossible
  exact Bool.false_ne_true impossible

/-- Adding swap to the repertoire makes the previously hidden bit necessary. -/
def swapOps : Unit → World → World := fun _ => swap
def expanded : PredicateSubalgebra World := stableHull swapOps B.contains

theorem swap_turns_power_into_clock : pull swap powered = ticking := by
  funext x
  exact (by decide : ∀ x : World, (power (swap x) = true) = (clock x = true)) x

theorem expanded_contains_clock : expanded.contains ticking := by
  rw [← swap_turns_power_into_clock]
  exact stable_hull swapOps B.contains () powered
    (generator_mem_hull swapOps B.contains powered power_question_available)

theorem expanded_strictly_larger : Included B expanded ∧ ¬ Included expanded B := by
  constructor
  · exact generator_mem_hull swapOps B.contains
  · intro h
    exact clock_question_unavailable (h ticking expanded_contains_clock)

theorem expanded_distinguishes_every_world (x y : World) : ObsEq expanded x y ↔ x = y := by
  constructor
  · intro h
    have hp := h powered (generator_mem_hull swapOps B.contains powered power_question_available)
    have hc := h ticking expanded_contains_clock
    exact (by decide : ∀ a b : World,
      (powered a = powered b) → (ticking a = ticking b) → a = b) x y hp hc
  · intro h
    cases h
    exact fun _ _ => rfl

def checks : List (String × Bool) :=
  [ ("subalgebra: power-flip preserves answerability",
      FiniteInformation.determines allWorlds power (fun x => power (flipPower x)))
  , ("subalgebra: stable need not mean unchanged",
      power (flipPower 0) != power 0)
  , ("subalgebra: hidden-bit flip leaves the view fixed",
      allWorlds.all fun x => power (flipClock x) == power x)
  , ("subalgebra: swap is rejected with the same-view pair 0,1",
      !(FiniteInformation.determines allWorlds power (fun x => power (swap x))))
  , ("subalgebra: retaining both bits supports swap",
      FiniteInformation.determines allWorlds (fun x => (power x, clock x))
        (fun x => (power (swap x), clock (swap x))))
  , ("subalgebra: choosing operations from the view is stable",
      FiniteInformation.determines allWorlds power (fun x => power (policyOps (power x) x)))
  , ("subalgebra: hidden-bit policy is rejected despite stable individual operations",
      !(FiniteInformation.determines allWorlds power (fun x => power (policyOps (clock x) x)))) ]

end Thinker.SubalgebraExamples
