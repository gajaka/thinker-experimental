import ThinkerLean.Core

namespace Thinker.Information

universe u v w z
variable {W : Type u} {A : Type v} {B : Type w} {D : Type z}

/-- In this layer an inquiry returns an answer in each possible world.
This is additional chosen semantics, not a natural-language parser. -/
abbrev Determines (C : W → Prop) (q : W → A) (r : W → B) : Prop :=
  ∀ x y, C x → C y → q x = q y → r x = r y

abbrev SameInformation (C : W → Prop) (q : W → A) (r : W → B) : Prop :=
  Determines C q r ∧ Determines C r q

abbrev NewDistinction (C : W → Prop) (known : W → A) (q : W → B) : Prop :=
  ∃ x y, C x ∧ C y ∧ known x = known y ∧ q x ≠ q y

abbrev joint (q : W → A) (r : W → B) (x : W) := (q x, r x)

theorem determines_refl (C : W → Prop) (q : W → A) : Determines C q q :=
  fun _ _ _ _ h => h

theorem determines_trans {C : W → Prop} {q : W → A} {r : W → B} {s : W → D}
    (h : Determines C q r) (k : Determines C r s) : Determines C q s :=
  fun x y hx hy eq => k x y hx hy (h x y hx hy eq)

theorem sameInformation_equivalence (C : W → Prop) :
    Equivalence (SameInformation (A := A) (B := A) C) := by
  constructor
  · intro q
    exact ⟨determines_refl C q, determines_refl C q⟩
  · intro q r h
    exact ⟨h.2, h.1⟩
  · intro q r s h k
    exact ⟨determines_trans h.1 k.1, determines_trans k.2 h.2⟩

theorem determines_on_restricted_context {small large : W → Prop}
    {q : W → A} {r : W → B} (included : ∀ x, small x → large x)
    (h : Determines large q r) : Determines small q r :=
  fun x y hx hy eq => h x y (included x hx) (included y hy) eq

theorem injective_relabel_preserves_information (C : W → Prop) (q : W → A)
    (f : A → B) (injective : ∀ a b, f a = f b → a = b) :
    SameInformation C q (fun x => f (q x)) := by
  constructor
  · intro x y _ _ h
    exact congrArg f h
  · intro x y _ _ h
    exact injective (q x) (q y) h

theorem newDistinction_iff_not_determined {C : W → Prop} {known : W → A} {q : W → B} :
    NewDistinction C known q ↔ ¬ Determines C known q := by
  classical
  constructor
  · rintro ⟨x, y, hx, hy, same, different⟩ determines
    exact different (determines x y hx hy same)
  · intro notDetermined
    apply Classical.byContradiction
    intro noWitness
    apply notDetermined
    intro x y hx hy same
    apply Classical.byContradiction
    intro different
    exact noWitness ⟨x, y, hx, hy, same, different⟩

theorem joint_determines_left (C : W → Prop) (q : W → A) (r : W → B) :
    Determines C (joint q r) q :=
  fun _ _ _ _ h => congrArg Prod.fst h

theorem joint_determines_right (C : W → Prop) (q : W → A) (r : W → B) :
    Determines C (joint q r) r :=
  fun _ _ _ _ h => congrArg Prod.snd h

theorem joint_is_least_common_refinement {C : W → Prop} {q : W → A}
    {r : W → B} {s : W → D} (h : Determines C s q) (k : Determines C s r) :
    Determines C s (joint q r) := by
  intro x y hx hy eq
  exact Prod.ext (h x y hx hy eq) (k x y hx hy eq)

/-- Possible goal values at the current information cell. No probabilities. -/
abbrev Possible (C : W → Prop) (known : W → A) (goal : W → D) (x : W) (value : D) : Prop :=
  ∃ y, C y ∧ known y = known x ∧ goal y = value

/-- At least one feasible answer branch eliminates a formerly possible goal value.
This is potential information benefit, not observed progress or optimal priority. -/
abbrev GoalProgress (C : W → Prop) (known : W → A) (q : W → B) (goal : W → D) : Prop :=
  ∃ x, C x ∧ ∃ value, Possible C known goal x value ∧
    ¬ Possible C (joint known q) goal x value

theorem answering_cannot_add_goal_possibilities {C : W → Prop} {known : W → A}
    {q : W → B} {goal : W → D} {x : W} {value : D}
    (h : Possible C (joint known q) goal x value) : Possible C known goal x value := by
  obtain ⟨y, hy, heq, hv⟩ := h
  exact ⟨y, hy, congrArg Prod.fst heq, hv⟩

theorem determined_question_has_no_goal_progress {C : W → Prop} {known : W → A}
    {q : W → B} {goal : W → D} (h : Determines C known q) :
    ¬ GoalProgress C known q goal := by
  rintro ⟨x, hx, value, ⟨y, hy, heq, hv⟩, eliminated⟩
  exact eliminated ⟨y, hy, Prod.ext heq (h y x hy hx heq), hv⟩

theorem goal_progress_requires_new_distinction {C : W → Prop} {known : W → A}
    {q : W → B} {goal : W → D} (h : GoalProgress C known q goal) :
    NewDistinction C known q :=
  newDistinction_iff_not_determined.mpr
    (fun determined => determined_question_has_no_goal_progress determined h)

theorem settled_goal_has_no_progress {C : W → Prop} {known : W → A}
    {q : W → B} {goal : W → D} (h : Determines C known goal) :
    ¬ GoalProgress C known q goal := by
  rintro ⟨x, hx, value, ⟨y, hy, heq, hv⟩, eliminated⟩
  have same : goal x = value := (h y x hy hx heq).symm.trans hv
  exact eliminated ⟨x, hx, rfl, same⟩

theorem completing_an_unresolved_goal_makes_progress {C : W → Prop} {known : W → A}
    {q : W → B} {goal : W → D} (openGoal : NewDistinction C known goal)
    (complete : Determines C (joint known q) goal) : GoalProgress C known q goal := by
  obtain ⟨x, y, hx, hy, heq, different⟩ := openGoal
  refine ⟨x, hx, goal y, ⟨y, hy, heq.symm, rfl⟩, ?_⟩
  rintro ⟨z, hz, hzx, hzy⟩
  exact different ((complete z x hz hx hzx).symm.trans hzy)

theorem empty_context_determines_everything (q : W → A) (r : W → B) :
    Determines (fun _ => False) q r :=
  fun _ _ hx _ _ => hx.elim

/-- Bridge to the existing acceptance-contract layer at one actual world. -/
def answerAt (q : W → A) (world : W) : Question A :=
  ⟨fun answer => answer = q world⟩

theorem answerAt_sound {q : W → A} {world : W} (s : Solution (answerAt q world)) :
    s.val = q world := s.property

end Thinker.Information
