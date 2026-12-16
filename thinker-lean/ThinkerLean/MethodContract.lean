import ThinkerLean.ResearchKernel

/-! Parametric method contracts and result admission. Facts, methods and goals
are supplied data, not a fixed seven-method catalogue. Semantic checker soundness
is an explicit hypothesis; the Boolean admission checker does not prove evidence
true or verify Python, JSON interpretation, skill prose or filesystem behavior. -/
namespace Thinker.MethodContract

inductive Kind where
  | derive | expand | check
  deriving DecidableEq, Repr

inductive Outcome where
  | progress | negative | inconclusive | failure
  deriving DecidableEq, Repr

structure Fact (α : Type) where
  id : α
  meaning : String
  control : Bool
  positive : List String
  negative : List String
  deriving DecidableEq, Repr

structure Snapshot (α : Type) where
  scope : String
  facts : List (Fact α)
  deriving DecidableEq, Repr

structure Method (α : Type) where
  id : String
  requires : List (ResearchKernel.Literal α)
  writes : List α
  contributes : List α
  kind : Kind
  cost : Nat
  outcomes : List Outcome

def Retains {α : Type} (old new : Fact α) : Prop :=
  old.id = new.id ∧ old.meaning = new.meaning ∧ old.control = new.control ∧
    (∀ e ∈ old.positive, e ∈ new.positive) ∧ (∀ e ∈ old.negative, e ∈ new.negative)

def RetainsSnapshot {α : Type} (old new : Snapshot α) : Prop :=
  ∀ f ∈ old.facts, ∃ g ∈ new.facts, Retains f g

def Unresolved (outcome : Outcome) : Prop := outcome = .inconclusive ∨ outcome = .failure

def ValidResult {α : Type} (m : Method α) (old new : Snapshot α) (outcome : Outcome) : Prop :=
  outcome ∈ m.outcomes ∧ old.scope = new.scope ∧
  (∀ f ∈ old.facts, ∃ g ∈ new.facts, Retains f g ∧ (f ≠ g → f.id ∈ m.writes)) ∧
  (∀ g ∈ new.facts, (¬ ∃ f ∈ old.facts, f.id = g.id) →
    m.kind = .expand ∧ g.positive = [] ∧ g.negative = []) ∧
  (Unresolved outcome → (∀ f ∈ old.facts, f ∈ new.facts) ∧
                        (∀ g ∈ new.facts, g ∈ old.facts))

instance {α : Type} [DecidableEq α] (f g : Fact α) : Decidable (Retains f g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance (o : Outcome) : Decidable (Unresolved o) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance {α : Type} [DecidableEq α] (m : Method α) (s t : Snapshot α) (o : Outcome) :
    Decidable (ValidResult m s t o) := by
  have h1 : Decidable (∀ f ∈ s.facts, ∃ g ∈ t.facts,
      Retains f g ∧ (f ≠ g → f.id ∈ m.writes)) := inferInstance
  have h2 : Decidable (∀ g ∈ t.facts, (¬ ∃ f ∈ s.facts, f.id = g.id) →
      m.kind = .expand ∧ g.positive = [] ∧ g.negative = []) := inferInstance
  have h3 : Decidable (Unresolved o → (∀ f ∈ s.facts, f ∈ t.facts) ∧
      (∀ g ∈ t.facts, g ∈ s.facts)) := inferInstance
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ h1 (@instDecidableAnd _ _ h2 h3)))

def checkResult {α : Type} [DecidableEq α]
    (m : Method α) (old new : Snapshot α) (outcome : Outcome) : Bool :=
  decide (ValidResult m old new outcome)

theorem checker_sound {α : Type} [DecidableEq α]
    (m : Method α) (s t : Snapshot α) (o : Outcome)
    (h : checkResult m s t o = true) : ValidResult m s t o := of_decide_eq_true h

theorem checker_complete {α : Type} [DecidableEq α]
    (m : Method α) (s t : Snapshot α) (o : Outcome)
    (h : ValidResult m s t o) : checkResult m s t o = true := by
  exact decide_eq_true h

theorem accepted_preserves_scope {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) : s.scope = t.scope := h.2.1

theorem accepted_retains_facts_and_evidence {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) : RetainsSnapshot s t := by
  intro f hf
  obtain ⟨g, hg, keep, _⟩ := h.2.2.1 f hf
  exact ⟨g, hg, keep⟩

theorem protected_fact_unchanged {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) (f : Fact α)
    (member : f ∈ s.facts) (outside : f.id ∉ m.writes) : f ∈ t.facts := by
  obtain ⟨g, hg, _, changed⟩ := h.2.2.1 f member
  have eq : f = g := Classical.byContradiction (fun ne => outside (changed ne))
  exact eq.symm ▸ hg

theorem fresh_facts_are_open {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) (g : Fact α) (member : g ∈ t.facts)
    (fresh : ¬ ∃ f ∈ s.facts, f.id = g.id) :
    m.kind = .expand ∧ g.positive = [] ∧ g.negative = [] := h.2.2.2.1 g member fresh

theorem nonexpansion_cannot_add_facts {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) (no : m.kind ≠ .expand)
    (g : Fact α) (member : g ∈ t.facts) : ∃ f ∈ s.facts, f.id = g.id := by
  apply Classical.byContradiction
  intro fresh
  exact no (fresh_facts_are_open m s t o h g member fresh).1

theorem unresolved_cannot_assert_facts {α : Type} (m : Method α) (s t : Snapshot α)
    (o : Outcome) (h : ValidResult m s t o) (unknown : Unresolved o) :
    (∀ f ∈ s.facts, f ∈ t.facts) ∧ (∀ g ∈ t.facts, g ∈ s.facts) := h.2.2.2.2 unknown

theorem undeclared_outcome_rejected {α : Type} [DecidableEq α]
    (m : Method α) (s t : Snapshot α) (o : Outcome) (no : o ∉ m.outcomes) :
    checkResult m s t o = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact no (checker_sound m s t o yes).1

theorem retains_refl {α : Type} (f : Fact α) : Retains f f :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩

theorem retains_trans {α : Type} (a b c : Fact α)
    (ab : Retains a b) (bc : Retains b c) : Retains a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.1.trans bc.2.2.1,
   fun e h => bc.2.2.2.1 e (ab.2.2.2.1 e h),
   fun e h => bc.2.2.2.2 e (ab.2.2.2.2 e h)⟩

theorem snapshot_retention_trans {α : Type} (a b c : Snapshot α)
    (ab : RetainsSnapshot a b) (bc : RetainsSnapshot b c) : RetainsSnapshot a c := by
  intro f hf
  obtain ⟨g, hg, fg⟩ := ab f hf
  obtain ⟨h, hh, gh⟩ := bc g hg
  exact ⟨h, hh, retains_trans f g h fg gh⟩

/-- Truth of retained evidence is not inferred from its presence. -/
def FactTrue {α : Type} (meaning : α → Prop) (f : Fact α) : Prop :=
  (f.positive ≠ [] → meaning f.id) ∧ (f.negative ≠ [] → ¬ meaning f.id)

def Sound {α : Type} (meaning : α → Prop) (s : Snapshot α) : Prop :=
  ∀ f ∈ s.facts, FactTrue meaning f

theorem open_fact_has_no_false_support {α : Type} (meaning : α → Prop) (f : Fact α)
    (hp : f.positive = []) (hn : f.negative = []) : FactTrue meaning f := by
  simp [FactTrue, hp, hn]

/-- A domain checker must justify every resulting fact in the write set.
Unchanged facts retain their truth; newly introduced questions remain open.
Unique identities prevent a duplicate ID from hiding an unvalidated assertion. -/
theorem accepted_sound_under_checked_writes {α : Type} (meaning : α → Prop)
    (m : Method α) (s t : Snapshot α) (o : Outcome) (h : ValidResult m s t o)
    (sound : Sound meaning s)
    (unique : ∀ f ∈ t.facts, ∀ g ∈ t.facts, f.id = g.id → f = g)
    (checked : ∀ f ∈ t.facts, f.id ∈ m.writes → FactTrue meaning f) : Sound meaning t := by
  intro g hg
  by_cases writes : g.id ∈ m.writes
  · exact checked g hg writes
  · by_cases old : ∃ f ∈ s.facts, f.id = g.id
    · obtain ⟨f, hf, same⟩ := old
      have outside : f.id ∉ m.writes := by simpa [same] using writes
      have member := protected_fact_unchanged m s t o h f hf outside
      have eq := unique f member g hg same
      exact eq ▸ sound f hf
    · obtain ⟨_, hp, hn⟩ := fresh_facts_are_open m s t o h g hg old
      exact open_fact_has_no_false_support meaning g hp hn

structure Session (α : Type) where
  snapshot : Snapshot α
  history : List String

def Step {α : Type} (m : Method α) (o : Outcome) (event : String)
    (s t : Session α) : Prop :=
  ValidResult m s.snapshot t.snapshot o ∧ t.history = s.history ++ [event]

inductive Evolution {α : Type} : Session α → Session α → Prop where
  | refl (s) : Evolution s s
  | next {s t u} (prior : Evolution s t) (m o event)
      (step : Step m o event t u) : Evolution s u

theorem evolution_preserves_scope {α : Type} (s t : Session α) (h : Evolution s t) :
    s.snapshot.scope = t.snapshot.scope := by
  induction h with
  | refl => rfl
  | next _ _ _ _ step ih => exact ih.trans step.1.2.1

theorem evolution_retains_evidence {α : Type} (s t : Session α) (h : Evolution s t) :
    RetainsSnapshot s.snapshot t.snapshot := by
  induction h with
  | refl => exact fun f hf => ⟨f, hf, retains_refl f⟩
  | next _ m o _ step ih =>
    exact snapshot_retention_trans _ _ _ ih (accepted_retains_facts_and_evidence m _ _ o step.1)

theorem evolution_preserves_history_prefix {α : Type} (s t : Session α) (h : Evolution s t) :
    ∃ suffix, t.history = s.history ++ suffix := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | next _ _ _ event step ih =>
    obtain ⟨suffix, eq⟩ := ih
    exact ⟨suffix ++ [event], by simp [step.2, eq, List.append_assoc]⟩

end Thinker.MethodContract
