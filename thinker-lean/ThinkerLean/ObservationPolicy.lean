import Std

namespace Thinker.ObservationPolicy

/- Structural guarantees for a common observation policy. Costs are natural
   numbers in common scaled units. Probabilistic adequacy, exact expectation
   calculation and Python correspondence are separate obligations. -/

inductive Policy (Action Outcome Answer : Type) where
  | answer : Answer → Policy Action Outcome Answer
  | observe : Action → (Outcome → Policy Action Outcome Answer) → Policy Action Outcome Answer

variable {Action Outcome Answer Model World Observation PolicyType : Type}

def Admissible (cost : Action → Nat) (fuel budget : Nat) : Policy Action Outcome Answer → Prop
  | .answer _ => True
  | .observe a next => 0 < fuel ∧ cost a ≤ budget ∧
      ∀ z, Admissible cost (fuel - 1) (budget - cost a) (next z)

def spent (cost : Action → Nat) : Policy Action Outcome Answer → List Outcome → Nat
  | _, [] => 0
  | .answer _, _ => 0
  | .observe a next, z :: zs => cost a + spent cost (next z) zs

def observations : Policy Action Outcome Answer → List Outcome → Nat
  | _, [] => 0
  | .answer _, _ => 0
  | .observe _ next, z :: zs => 1 + observations (next z) zs

theorem admissible_continuation (cost : Action → Nat) (fuel budget : Nat)
    (a : Action) (next : Outcome → Policy Action Outcome Answer)
    (h : Admissible cost fuel budget (.observe a next)) (z : Outcome) :
    Admissible cost (fuel - 1) (budget - cost a) (next z) := h.2.2 z

theorem every_prefix_within_budget (cost : Action → Nat) (zs : List Outcome)
    (policy : Policy Action Outcome Answer) (fuel budget : Nat)
    (h : Admissible cost fuel budget policy) : spent cost policy zs ≤ budget := by
  induction zs generalizing policy fuel budget with
  | nil => simp [spent]
  | cons z zs ih =>
    cases policy with
    | answer a => simp [spent]
    | observe a next =>
      have hc := h.2.1
      have ht := ih (next z) (fuel - 1) (budget - cost a) (h.2.2 z)
      simp only [spent]
      omega

theorem every_prefix_within_horizon (cost : Action → Nat) (zs : List Outcome)
    (policy : Policy Action Outcome Answer) (fuel budget : Nat)
    (h : Admissible cost fuel budget policy) : observations policy zs ≤ fuel := by
  induction zs generalizing policy fuel budget with
  | nil => simp [observations]
  | cons z zs ih =>
    cases policy with
    | answer a => simp [observations]
    | observe a next =>
      have hf := h.1
      have ht := ih (next z) (fuel - 1) (budget - cost a) (h.2.2 z)
      simp only [observations]
      omega

def retain (prior : Model → World → Prop) (possible : Model → World → Observation → Prop)
    (history : List Observation) (m : Model) (w : World) : Prop :=
  prior m w ∧ ∀ z ∈ history, possible m w z

theorem history_extension_preserves_old_support
    (prior : Model → World → Prop) (possible : Model → World → Observation → Prop)
    (history : List Observation) (z : Observation) (m : Model) (w : World)
    (h : retain prior possible (history ++ [z]) m w) : retain prior possible history m w := by
  exact ⟨h.1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩

theorem positive_support_survives
    (prior : Model → World → Prop) (possible : Model → World → Observation → Prop)
    (history : List Observation) (z : Observation) (m : Model) (w : World)
    (h : retain prior possible history m w) (hz : possible m w z) :
    retain prior possible (history ++ [z]) m w := by
  refine ⟨h.1, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with old | latest
  · exact h.2 x old
  · have : x = z := by simpa using latest
    simpa [this] using hz

theorem impossible_history_excludes_model
    (prior : Model → World → Prop) (possible : Model → World → Observation → Prop)
    (history : List Observation) (m : Model)
    (impossible : ∀ w, ¬ retain prior possible history m w) :
    ¬ ∃ w, retain prior possible history m w := by
  rintro ⟨w, hw⟩; exact impossible w hw

/-- Exact minimization over a policy class containing the baseline cannot do worse.
    This assumes the optimality premise; it does not verify a search algorithm. -/
theorem contained_baseline_bound (admitted : PolicyType → Prop) (risk : PolicyType → Int)
    (best baseline : PolicyType) (optimal : ∀ p, admitted p → risk best ≤ risk p)
    (included : admitted baseline) : risk best ≤ risk baseline := optimal baseline included

end Thinker.ObservationPolicy
