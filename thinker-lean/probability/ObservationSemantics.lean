/- Observation semantics independent of the Python policy compiler.
   Raw input probabilities and logical exclusions remain declared premises. -/
module

public import ThinkerProbability

@[expose] public section

namespace ThinkerProbability.Observation

inductive Plan where
  | answer : Nat → Plan
  | observe : Nat → List (Nat × Plan) → Plan
deriving Repr

abbrev History := List (Nat × Nat)

def branch (branches : List (Nat × Plan)) (z : Nat) : Option Plan :=
  (branches.find? (fun p => p.1 == z)).map Prod.snd

def follow (p : Plan) : History → Option Plan
  | [] => some p
  | (a,z) :: h => match p with
    | .answer _ => none
    | .observe b branches => if a = b then
        match branch branches z with
        | none => none
        | some child => follow child h
      else none

def action (p : Plan) (h : History) : Option Nat :=
  match follow p h with
  | some (.observe a _) => some a
  | _ => none

def finished (p : Plan) (h : History) : Bool :=
  match follow p h with
  | some (.answer _) => true
  | _ => false

/-- The selected observation or final recommendation, not target truth. -/
def decision (p : Plan) (h : History) : Option (Bool × Nat) :=
  match follow p h with
  | some (.answer a) => some (false, a)
  | some (.observe a _) => some (true, a)
  | none => none

def stepCost (p : Plan) (cost : Nat → ℚ) (h : History) : ℚ :=
  match action p h with
  | some a => cost a
  | none => 0

def remaining (cost : Nat → ℚ) (budget : ℚ) (h : History) : ℚ :=
  budget - (h.map (fun az => cost az.1)).sum

structure Experiment (W : Type*) where
  prior : W → ℚ
  likelihood : Nat → W → Nat → ℚ

variable {W : Type*} [Fintype W]

def pathLikelihood (E : Experiment W) (w : W) : History → ℚ
  | [] => 1
  | (a,z) :: h => E.likelihood a w z * pathLikelihood E w h

def joint (E : Experiment W) (h : History) (w : W) : ℚ :=
  E.prior w * pathLikelihood E w h

def mass (E : Experiment W) (h : History) : ℚ := ∑ w, joint E h w

def posterior (E : Experiment W) (h : History) (w : W) : ℚ :=
  joint E h w / mass E h

def predictive (E : Experiment W) (h : History) (a z : Nat) : ℚ :=
  ∑ w, posterior E h w * E.likelihood a w z

omit [Fintype W] in
theorem pathLikelihood_append (E : Experiment W) (w : W) (h k : History) :
    pathLikelihood E w (h ++ k) = pathLikelihood E w h * pathLikelihood E w k := by
  induction h with
  | nil => simp [pathLikelihood]
  | cons p h ih => cases p; simp [pathLikelihood, ih, mul_assoc]

omit [Fintype W] in
theorem joint_snoc (E : Experiment W) (h : History) (a z : Nat) (w : W) :
    joint E (h ++ [(a,z)]) w = joint E h w * E.likelihood a w z := by
  simp [joint, pathLikelihood_append, pathLikelihood, mul_assoc]

theorem predictive_ratio (E : Experiment W) (h : History) (a z : Nat) :
    predictive E h a z = mass E (h ++ [(a,z)]) / mass E h := by
  simp only [predictive, posterior, mass, joint_snoc]
  simp_rw [div_mul_eq_mul_div]
  exact (Finset.sum_div ..).symm

theorem posterior_normalized (E : Experiment W) (h : History) (hm : mass E h ≠ 0) :
    ∑ w, posterior E h w = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self hm

theorem predictive_normalized (E : Experiment W) (h : History) (outcomes : Finset Nat)
    (a : Nat) (hm : mass E h ≠ 0)
    (hl : ∀ w, ∑ z ∈ outcomes, E.likelihood a w z = 1) :
    ∑ z ∈ outcomes, predictive E h a z = 1 := by
  simp only [predictive]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hl, mul_one]
  exact posterior_normalized E h hm

/-- Logical possibilities are not inferred from zero prior mass. -/
def possible (allowed : Nat → W → Nat → Bool) (h : History) (w : W) : Bool :=
  h.all (fun p => allowed p.1 w p.2)

omit [Fintype W] in
theorem possible_snoc (allowed : Nat → W → Nat → Bool) (h : History)
    (a z : Nat) (w : W) :
    possible allowed (h ++ [(a,z)]) w = (possible allowed h w && allowed a w z) := by
  simp [possible]

omit [Fintype W] in
theorem possible_refines (allowed : Nat → W → Nat → Bool) (h : History)
    (a z : Nat) (w : W) (hp : possible allowed (h ++ [(a,z)]) w = true) :
    possible allowed h w = true := by
  rw [possible_snoc, Bool.and_eq_true] at hp
  exact hp.1

variable {S : Type*}

/-- The reference transition is computed directly from source observation data
    and source policy, using histories as state names. -/
def kernel (E : Experiment W) (p : Plan) (outcomes : Finset Nat)
    (h k : History) : ℚ :=
  if finished p h then (if h = k then 1 else 0) else
    match action p h with
    | none => 0
    | some a => ∑ z ∈ outcomes, if k = h ++ [(a,z)] then predictive E h a z else 0

structure Translation (E : Experiment W) (p : Plan) (outcomes : Finset Nat)
    (history : S → History) (start : S) (K : S → S → ℚ) : Prop where
  initial : history start = []
  unique : ∀ s t, history s = history t → s = t
  positive : ∀ s, 0 < mass E (history s)
  validPrefix : ∀ s, (follow p (history s)).isSome = true
  complete : ∀ s, (action p (history s)).isSome = true → ∀ z : outcomes,
    0 < predictive E (history s) ((action p (history s)).getD 0) z →
      ∃ t, history t = history s ++ [((action p (history s)).getD 0,z.val)]
  transitions : ∀ s t, K s t = kernel E p outcomes (history s) (history t)

/-- Histories reachable by positive-probability observations of the given policy. -/
inductive Reachable (E : Experiment W) (p : Plan) (outcomes : Finset Nat) : History → Prop
  | initial : Reachable E p outcomes []
  | step {h : History} {a z : Nat} : Reachable E p outcomes h →
      action p h = some a → z ∈ outcomes → 0 < predictive E h a z →
      Reachable E p outcomes (h ++ [(a,z)])

theorem translation_covers_reachable (E : Experiment W) (p : Plan) (outcomes : Finset Nat)
    (history : S → History) (start : S) (K : S → S → ℚ)
    (hc : Translation E p outcomes history start K) (h : History)
    (hr : Reachable E p outcomes h) : ∃ s, history s = h := by
  induction hr with
  | initial => exact ⟨start, hc.initial⟩
  | step hr ha hz hp ih =>
    obtain ⟨s, hs⟩ := ih
    have complete := hc.complete s
    rw [hs, ha] at complete
    exact complete rfl ⟨_, hz⟩ hp

theorem translation_unique_representative (E : Experiment W) (p : Plan) (outcomes : Finset Nat)
    (history : S → History) (start : S) (K : S → S → ℚ)
    (hc : Translation E p outcomes history start K) (h : History)
    (hr : Reachable E p outcomes h) : ∃! s, history s = h := by
  obtain ⟨s, hs⟩ := translation_covers_reachable E p outcomes history start K hc h hr
  exact ⟨s, hs, fun t ht => hc.unique t s (ht.trans hs.symm)⟩

end ThinkerProbability.Observation
