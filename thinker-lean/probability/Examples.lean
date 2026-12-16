import ThinkerProbability

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace ThinkerProbability.Examples

/-- Authored erasure-channel control: a retry succeeds with probability 1/2.
    `false` is unresolved. Action `false` waits; action `true` retries. -/
def reduced : Controlled Bool Bool where
  transition s a t := if s || !a then (if s = t then 1 else 0) else 1/2
  enabled _ _ := true
  cost s a := if !s && a then 1 else 0
  resolved := id
  finished := id

/-- A log bit retained by transitions, irrelevant to the scientific result. -/
def full : Controlled (Bool × Bool) Bool where
  transition s a t := if t.2 = s.2 then reduced.transition s.1 a t.1 else 0
  enabled _ _ := true
  cost s a := reduced.cost s.1 a
  resolved s := s.1
  finished s := s.1

theorem valid : Valid reduced := by unfold Valid; decide +kernel

theorem compatible : ActionCompatible full reduced Prod.fst := by
  constructor <;> decide +kernel

theorem forget_log_closed :
    RepairObservableKernel.KernelClosed (induced full (fun _ => true) full.resolved)
      (RepairObservable.projectionAlgebra Prod.fst) := by
  apply policy_observable_closed full reduced Prod.fst compatible
    (fun _ => true) (fun _ => true) (by intro s; rfl) (by decide)
  intro b
  exact ⟨(b, false), rfl⟩

theorem cost_preserved (n : ℕ) (s : Bool × Bool) :
    costToGo full (fun _ => true) n s = costToGo reduced (fun _ => true) n s.1 :=
  finite_cost_preserved full reduced Prod.fst compatible _ _ (by intro s; rfl) (by decide) n s

theorem finite_cost : costToGo reduced (fun _ => true) 2 false = 3/2 := by decide +kernel

def retry := induced reduced (fun _ => true) reduced.resolved
def duration (s : Bool) : ℚ := if s then 0 else 2

theorem retry_mean_certificate : MeanCertificate retry duration := by decide +kernel

theorem retry_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (history : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → Bool) (hX : FiniteDrift.Realization retry μ history X)
    (hi : ∀ ω, X 0 ω = false) :
    FiniteDrift.expectedHitCount retry μ X = ENNReal.ofReal 2 := by
  exact mean_certificate_sound retry duration retry_mean_certificate μ history X hX false hi

/-- Reading the forgotten bit to choose an action defeats policy transfer. -/
theorem hidden_policy_not_reduced :
    ¬ ∃ ρ : Bool → Bool, ∀ s : Bool × Bool, s.2 = ρ s.1 := by
  exact different_actions_prevent_factorization Prod.fst Prod.snd
    (false,false) (false,true) rfl (by decide)

end ThinkerProbability.Examples
