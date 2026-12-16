import Std

namespace Thinker.StepValueBounds

/- Conditional decision-value certificates in common scaled integer units.
   This proves the algebra and quantifier discipline below, not the Python
   enumerator, probability model, rational scaling or external model coverage. -/

def InBounds (value lower upper : Int) : Prop := lower ≤ value ∧ value ≤ upper

instance (value lower upper : Int) : Decidable (InBounds value lower upper) :=
  inferInstanceAs (Decidable (lower ≤ value ∧ value ≤ upper))

theorem gain_bounds {baseline risk lower upper : Int}
    (h : InBounds risk lower upper) :
    InBounds (baseline - risk) (baseline - upper) (baseline - lower) := by
  rcases h with ⟨hl, hu⟩
  constructor <;> omega

theorem positive_lower_gain {value lower upper : Int}
    (h : InBounds value lower upper) (positive : 0 < lower) : 0 < value := by
  rcases h with ⟨hl, hu⟩; omega

theorem nonpositive_upper_gain {value lower upper : Int}
    (h : InBounds value lower upper) (nonpositive : upper ≤ 0) : value ≤ 0 := by
  rcases h with ⟨hl, hu⟩; omega

theorem separated_bounds {a b la ua lb ub : Int}
    (ha : InBounds a la ua) (hb : InBounds b lb ub) (gap : ub < la) : b < a := by
  rcases ha with ⟨hal, hau⟩; rcases hb with ⟨hbl, hbu⟩; omega

/-- One candidate's bound must hold for every model, under that SAME policy. -/
theorem common_policy_dominates {Policy Model : Type}
    (risk : Policy → Model → Int) (chosen : Policy) (alternatives : List Policy)
    (upper lower : Int)
    (chosenBound : ∀ m, risk chosen m ≤ upper)
    (otherBound : ∀ p ∈ alternatives, ∃ m, lower ≤ risk p m)
    (gap : upper < lower) :
    ∀ p ∈ alternatives, ∃ adverse, ∀ m, risk chosen m < risk p adverse := by
  intro p hp
  obtain ⟨adverse, h⟩ := otherBound p hp
  refine ⟨adverse, ?_⟩
  intro m
  have hc := chosenBound m
  omega

/-- This is relative to the supplied catalogue, not a global stopping rule. -/
theorem catalogue_nonpositive {Action : Type} (actions : List Action)
    (value upper : Action → Int)
    (sound : ∀ a ∈ actions, value a ≤ upper a)
    (nonpositive : ∀ a ∈ actions, upper a ≤ 0) :
    ∀ a ∈ actions, value a ≤ 0 := by
  intro a ha
  have hs := sound a ha
  have hn := nonpositive a ha
  omega

def orientationRisk (policy model : Bool) : Int := if policy = model then 0 else 10

theorem model_specific_policy_exists :
    ∀ m, ∃ p, orientationRisk p m = 0 := by
  intro m; exact ⟨m, by simp [orientationRisk]⟩

theorem no_common_perfect_policy :
    ¬ ∃ p, ∀ m, orientationRisk p m = 0 := by
  rintro ⟨p, h⟩
  cases p
  · have := h true; simp [orientationRisk] at this
  · have := h false; simp [orientationRisk] at this

def checks : List (String × Bool) := [
  ("step value: risk bounds reverse into gain bounds", decide (InBounds (20 - 14) (20 - 16) (20 - 12))),
  ("step value: each known model has a perfect response", decide (∀ m, ∃ p, orientationRisk p m = 0)),
  ("step value: unknown model cannot select its own response", decide (¬ ∃ p, ∀ m, orientationRisk p m = 0))]

end Thinker.StepValueBounds
