/- Fixed-policy certificates and action-wise reduction for research models.
   Imported hitting-time results are from the pinned PPGraph library.
   No claim about the Python compiler or real experiment probabilities. -/
module

public import PPGraph.Finite.Lumping.Basic
public import PPGraph.Repair.ObservableKernel

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ThinkerProbability

variable {S A R Ω W Answer : Type*}
variable [Fintype S] [DecidableEq S]

/-- Nonempty logical support and a single target answer, independent of priors. -/
def Determined (possible : W → Bool) (answer : W → Answer) : Prop :=
  (∃ w, possible w = true) ∧
  ∀ u v, possible u = true → possible v = true → answer u = answer v

theorem determined_refinement (p q : W → Bool) (a : W → Answer)
    (hp : Determined p a) (hne : ∃ w, q w = true)
    (href : ∀ w, q w = true → p w = true) : Determined q a :=
  ⟨hne, fun u v hu hv => hp.2 u v (href u hu) (href v hv)⟩

theorem empty_not_determined (a : W → Answer) :
    ¬ Determined (fun _ => false) a := by
  rintro ⟨⟨w, hw⟩, _⟩
  cases hw

structure Controlled (S A : Type*) where
  transition : S → A → S → ℚ
  enabled : S → A → Bool
  cost : S → A → ℚ
  resolved : S → Bool
  finished : S → Bool

def Admissible (C : Controlled S A) (π : S → A) : Prop :=
  ∀ s, C.enabled s (π s) = true

def Valid (C : Controlled S A) : Prop :=
  (∀ s a, C.enabled s a = true → ∀ t, 0 ≤ C.transition s a t) ∧
  (∀ s a, C.enabled s a = true → ∑ t, C.transition s a t = 1) ∧
  ∀ s a, C.enabled s a = true → 0 ≤ C.cost s a

/-- A target is chosen explicitly; finishing is never substituted for resolving. -/
def induced (C : Controlled S A) (π : S → A) (goal : S → Bool) : FiniteDrift.Model S :=
  ⟨fun s t => C.transition s (π s) t, goal⟩

omit [DecidableEq S] in
theorem induced_stochastic (C : Controlled S A) (π : S → A) (g : S → Bool)
    (hv : Valid C) (hp : Admissible C π) : FinitePotential.Stochastic (induced C π g) :=
  ⟨fun s t => hv.1 s (π s) (hp s) t, fun s => hv.2.1 s (π s) (hp s)⟩

variable [Fintype R] [DecidableEq R]

/-- Preserve every available action, not only one chosen transition graph. -/
structure ActionCompatible (C : Controlled S A) (D : Controlled R A) (q : S → R) : Prop where
  enabled : ∀ s a, C.enabled s a = D.enabled (q s) a
  cost : ∀ s a, C.enabled s a = true → C.cost s a = D.cost (q s) a
  resolved : ∀ s, C.resolved s = D.resolved (q s)
  finished : ∀ s, C.finished s = D.finished (q s)
  mass : ∀ s a, C.enabled s a = true → ∀ r,
    (∑ t, if q t = r then C.transition s a t else 0) = D.transition (q s) a r

omit [DecidableEq S] [Fintype R] in
theorem lifted_admissible (C : Controlled S A) (D : Controlled R A) (q : S → R)
    (h : ActionCompatible C D q) (ρ : R → A) (hp : Admissible D ρ) :
    Admissible C (ρ ∘ q) := by
  intro s
  simpa only [Function.comp_apply, h.enabled] using hp (q s)

omit [DecidableEq S] [Fintype R] in
theorem policy_compatible (C : Controlled S A) (D : Controlled R A) (q : S → R)
    (h : ActionCompatible C D q) (π : S → A) (ρ : R → A)
    (hp : Admissible C π) (hf : ∀ s, π s = ρ (q s))
    (g : S → Bool) (gr : R → Bool) (hg : ∀ s, g s = gr (q s)) :
    FiniteLumping.Compatible (induced C π g) (induced D ρ gr) q := by
  refine ⟨hg, ?_⟩
  intro s r
  simpa only [induced, hf] using h.mass s (π s) (hp s) r

omit [DecidableEq S] [Fintype R] in
theorem selected_cost_preserved (C : Controlled S A) (D : Controlled R A) (q : S → R)
    (h : ActionCompatible C D q) (π : S → A) (ρ : R → A)
    (hp : Admissible C π) (hf : ∀ s, π s = ρ (q s)) (s : S) :
    C.cost s (π s) = D.cost (q s) (ρ (q s)) := by
  simpa only [hf] using h.cost s (π s) (hp s)

def costToGo (C : Controlled S A) (π : S → A) : ℕ → S → ℚ
  | 0, _ => 0
  | n + 1, s => C.cost s (π s) + ∑ t, C.transition s (π s) t * costToGo C π n t

theorem finite_cost_preserved (C : Controlled S A) (D : Controlled R A) (q : S → R)
    (h : ActionCompatible C D q) (π : S → A) (ρ : R → A)
    (hp : Admissible C π) (hf : ∀ s, π s = ρ (q s)) (n : ℕ) (s : S) :
    costToGo C π n s = costToGo D ρ n (q s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [costToGo]
    rw [selected_cost_preserved C D q h π ρ hp hf]
    congr 1
    simp_rw [ih]
    exact FiniteLumping.weighted_projection
      (induced C π C.resolved) (induced D ρ D.resolved) q
      (policy_compatible C D q h π ρ hp hf _ _ h.resolved) (costToGo D ρ n) s

omit [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] in
theorem different_actions_prevent_factorization (q : S → R) (π : S → A)
    (s t : S) (hq : q s = q t) (hne : π s ≠ π t) :
    ¬ ∃ ρ : R → A, ∀ u, π u = ρ (q u) := by
  rintro ⟨ρ, hρ⟩
  apply hne
  rw [hρ s, hρ t, hq]

theorem policy_observable_closed (C : Controlled S A) (D : Controlled R A) (q : S → R)
    (h : ActionCompatible C D q) (π : S → A) (ρ : R → A)
    (hp : Admissible C π) (hf : ∀ s, π s = ρ (q s)) (hq : Function.Surjective q) :
    RepairObservableKernel.KernelClosed (induced C π C.resolved)
      (RepairObservable.projectionAlgebra q) := by
  apply RepairObservableKernel.fiberLocal_kernelClosed _ _ hq
  exact (RepairObservableKernel.compatible_local _ _ q
    (policy_compatible C D q h π ρ hp hf _ _ h.resolved)).1

/-- Local checkable obligations; the expectation conclusion is imported below. -/
def MeanCertificate (M : FiniteDrift.Model S) (f : S → ℚ) : Prop :=
  FinitePotential.Stochastic M ∧ FinitePotential.Absorbing M ∧ FinitePotential.Equations M f

instance (M : FiniteDrift.Model S) (f : S → ℚ) : Decidable (MeanCertificate M f) := by
  unfold MeanCertificate FinitePotential.Stochastic FinitePotential.Absorbing FinitePotential.Equations
  infer_instance

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]

theorem mean_certificate_sound (M : FiniteDrift.Model S) (f : S → ℚ)
    (hc : MeanCertificate M f) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (history : Filtration ℕ mΩ) (X : ℕ → Ω → S)
    (hX : FiniteDrift.Realization M μ history X) (s₀ : S) (hi : ∀ ω, X 0 ω = s₀) :
    FiniteDrift.expectedHitCount M μ X = ENNReal.ofReal (f s₀ : ℝ) :=
  FinitePotential.expectedHitCount_fixed_eq_of_equations M f hc.1 hc.2.1 hc.2.2 μ history X hX s₀ hi

theorem obstruction_sound (M : FiniteDrift.Model S) (hm : FinitePotential.Stochastic M)
    (U : S → Bool) (hc : FinitePotential.checkClosedBad M U = true)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (history : Filtration ℕ mΩ)
    (X : ℕ → Ω → S) (hX : FiniteDrift.Realization M μ history X)
    (s₀ : S) (hs : U s₀ = true) (hi : ∀ ω, X 0 ω = s₀) :
    FiniteDrift.expectedHitCount M μ X = ⊤ :=
  FinitePotential.expectedHitCount_closedBad_eq_top M hm U hc μ history X hX s₀ hs hi

end ThinkerProbability
