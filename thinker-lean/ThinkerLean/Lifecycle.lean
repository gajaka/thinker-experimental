import ThinkerLean.RecordChecker

namespace Thinker

universe u
variable {A : Type u}

/-- Immutable interpretation and provenance of one precisely defined inquiry. -/
structure Artifact (A : Type u) where
  id : Nat
  meaning : String
  purpose : String
  context : String
  contract : Question A

structure ResearchState (A : Type u) where
  artifact : Artifact A
  work : WorkStatus
  interest : Interest
  answer : Option A

def Sound (s : ResearchState A) : Prop :=
  ∀ a, s.answer = some a → s.artifact.contract.accepts a

inductive Edit (A : Type u) where
  | setWork (value : WorkStatus)
  | setInterest (value : Interest)
  | recordAnswer (value : A)
  | clearAnswer

def applyEdit (s : ResearchState A) : Edit A → ResearchState A
  | .setWork w => { s with work := w }
  | .setInterest i => { s with interest := i }
  | .recordAnswer a => { s with answer := some a }
  | .clearAnswer => { s with answer := none }

/-- Recording an answer requires its actual contract, not a review flag. -/
def Admissible (s : ResearchState A) : Edit A → Prop
  | .recordAnswer a => s.artifact.contract.accepts a
  | _ => True

theorem edit_preserves_artifact (s : ResearchState A) (edit : Edit A) :
    (applyEdit s edit).artifact = s.artifact := by
  cases edit <;> rfl

theorem work_preserves_answer (s : ResearchState A) (w : WorkStatus) :
    (applyEdit s (.setWork w)).answer = s.answer := rfl

theorem interest_preserves_answer (s : ResearchState A) (i : Interest) :
    (applyEdit s (.setInterest i)).answer = s.answer := rfl

theorem edit_preserves_sound {s : ResearchState A} (hs : Sound s) (edit : Edit A)
    (ha : Admissible s edit) : Sound (applyEdit s edit) := by
  cases edit with
  | setWork w => exact hs
  | setInterest i => exact hs
  | recordAnswer a =>
    intro b hb
    have hab : a = b := Option.some.inj hb
    subst b
    exact ha
  | clearAnswer =>
    intro b hb
    cases hb

/-- Finite accepted evolutions; each edge retains its admissibility proof. -/
inductive Evolution : ResearchState A → ResearchState A → Prop where
  | refl (s) : Evolution s s
  | step {start current} (path : Evolution start current) (edit : Edit A)
      (allowed : Admissible current edit) : Evolution start (applyEdit current edit)

theorem evolution_preserves_sound {start finish : ResearchState A}
    (path : Evolution start finish) (hs : Sound start) : Sound finish := by
  induction path with
  | refl => exact hs
  | step path edit allowed ih => exact edit_preserves_sound ih edit allowed

theorem evolution_preserves_artifact {start finish : ResearchState A}
    (path : Evolution start finish) : finish.artifact = start.artifact := by
  induction path with
  | refl => rfl
  | step path edit _ ih => exact (edit_preserves_artifact _ edit).trans ih

/-- An explicit countercondition for this particular preservation requirement.
This does not define a general algebraic dual called a contra-invariant. -/
def BreaksSoundness (s : ResearchState A) (edit : Edit A) : Prop :=
  Sound s ∧ ¬ Sound (applyEdit s edit)

theorem inadmissible_answer_breaks_soundness {s : ResearchState A} (hs : Sound s)
    (a : A) (bad : ¬ s.artifact.contract.accepts a) :
    BreaksSoundness s (.recordAnswer a) := by
  refine ⟨hs, ?_⟩
  intro h
  exact bad (h a rfl)

theorem admissible_edit_cannot_break {s : ResearchState A} {edit : Edit A}
    (ha : Admissible s edit) : ¬ BreaksSoundness s edit := by
  intro h
  exact h.2 (edit_preserves_sound h.1 edit ha)

end Thinker
