import Std

namespace Thinker.ObstructionSelection

/- An exact four-outcome benchmark, not a biochemical reaction model.
   Each outcome has probability 1/4. Integer means and variances below are
   justified by their moment identities. Python correspondence is tested,
   not proved by these theorems. -/

inductive Coupling where
  | independent | shared | opposed
  deriving DecidableEq, Repr

structure Model where
  coupling : Coupling
  gain : Int
  bias : Int
  amplitude : Nat
  delay : Nat
  deriving Repr

def errors (c : Coupling) : List Int := match c with
  | .independent => [0, 2, -2, 0]
  | .shared => [0, 0, 0, 0]
  | .opposed => [2, 2, -2, -2]

def mean (m : Model) (x : Int) : Int := m.gain * x + m.bias
def output (m : Model) (x e : Int) : Int :=
  m.gain * (x + (m.amplitude : Int) * e) + m.bias
def variance (m : Model) : Int :=
  let s := m.gain * (m.amplitude : Int)
  match m.coupling with
  | .independent => 2 * s * s
  | .shared => 0
  | .opposed => 4 * s * s

def Tracks (m : Model) : Prop := ∀ x : Int, mean m x = x
def Meets (m : Model) (cap : Int) (deadline : Nat) : Prop :=
  Tracks m ∧ variance m ≤ cap ∧ m.delay ≤ deadline
def BlockedClass (m : Model) : Prop :=
  m.coupling = .independent ∧ m.gain = 1 ∧ 1 ≤ m.amplitude

theorem first_moment (m : Model) (x : Int) :
    ((errors m.coupling).map (output m x)).sum = 4 * mean m x := by
  cases m.coupling <;> simp [errors, output, mean] <;> grind

theorem centered_output (m : Model) (x e : Int) :
    output m x e - mean m x = m.gain * (m.amplitude : Int) * e := by
  simp [output, mean]; grind

theorem second_moment (m : Model) (x : Int) :
    ((errors m.coupling).map (fun e =>
      (output m x e - mean m x) * (output m x e - mean m x))).sum
      = 4 * variance m := by
  simp only [centered_output]
  cases hc : m.coupling <;> simp [errors, variance, hc] <;> grind

theorem tracks_iff (m : Model) : Tracks m ↔ m.gain = 1 ∧ m.bias = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [mean] at h0 h1
    omega
  · rintro ⟨ha, hb⟩ x
    simp [mean, ha, hb]

theorem class_lower_bound (m : Model) (h : BlockedClass m) : 2 ≤ variance m := by
  rcases h with ⟨hc, hg, hn⟩
  have hp : (1 : Int) ≤ (m.amplitude : Int) := by omega
  simp [variance, hc, hg]
  have hmul : (1 : Int) ≤ (m.amplitude : Int) * (m.amplitude : Int) := by
    have := Int.mul_le_mul hp hp (by omega) (by omega)
    simpa using this
  grind

theorem obstruction (m : Model) (cap : Int) (deadline : Nat)
    (h : BlockedClass m) (hc : cap < 2) : ¬ Meets m cap deadline := by
  intro hm
  have hb := class_lower_bound m h
  have hu := hm.2.1
  omega

theorem preserving_class_cannot_repair (f : Model → Model)
    (preserves : ∀ m, BlockedClass m → BlockedClass (f m))
    (m : Model) (h : BlockedClass m) (cap : Int) (hc : cap < 2)
    (deadline : Nat) : ¬ Meets (f m) cap deadline :=
  obstruction (f m) cap deadline (preserves m h) hc

def sharedModel : Model := ⟨.shared, 1, 0, 1, 2⟩
def independentModel : Model := ⟨.independent, 1, 0, 1, 1⟩
def opposedModel : Model := ⟨.opposed, 1, 0, 1, 1⟩

theorem shared_meets : Meets sharedModel 1 3 := by
  refine ⟨(tracks_iff _).2 ⟨rfl, rfl⟩, ?_, ?_⟩ <;> decide

theorem escaping_class_is_not_success :
    ¬ BlockedClass opposedModel ∧ ¬ Meets opposedModel 1 3 := by
  constructor
  · simp [BlockedClass, opposedModel]
  · intro h
    have hv : variance opposedModel ≤ 1 := h.2.1
    change (4 : Int) ≤ 1 at hv
    omega

theorem same_mean_different_variance :
    (∀ x, mean independentModel x = mean sharedModel x) ∧
    variance independentModel ≠ variance sharedModel := by
  constructor
  · intro x; rfl
  · decide

theorem zero_gain_breaks_tracking (m : Model) (h : m.gain = 0) : ¬ Tracks m := by
  intro ht
  have hg := ((tracks_iff m).1 ht).1
  omega

theorem success_requires_every_obligation (m : Model) (cap : Int) (deadline : Nat)
    (h : Meets m cap deadline) : Tracks m ∧ m.delay ≤ deadline :=
  ⟨h.1, h.2.2⟩

end Thinker.ObstructionSelection
