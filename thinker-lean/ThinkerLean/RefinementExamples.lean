import ThinkerLean.RefinementHistory

namespace Thinker.RefinementExamples
open Refinement RefinementHistory

abbrev bounded : Question Nat := ⟨fun n => n ≤ 10⟩
abbrev encoded : Question (Fin 11) := ⟨fun _ => True⟩

def encoding : AnswerIso bounded encoded where
  forward := ⟨fun n => ⟨n % 11, Nat.mod_lt _ (by decide)⟩, fun _ _ => trivial⟩
  backward := ⟨Fin.val, fun b _ => by have := b.isLt; omega⟩
  old_roundtrip n hn := Nat.mod_eq_of_lt (by change n ≤ 10 at hn; omega)
  new_roundtrip b _ := Fin.ext (Nat.mod_eq_of_lt b.isLt)

def encodeProposal : Proposal bounded encoded :=
  ⟨"Represent a bounded natural answer by Fin 11.", True, Fin.val⟩
theorem encode_certified : Certified encodeProposal :=
  ⟨fun _ b _ => by have := b.isLt; change b.val ≤ 10; omega⟩

def oldVersion : Version where
  Answer := Nat
  state := ⟨⟨0, "Produce a natural number at most ten.", "Choose a bounded answer.",
    "Exact natural arithmetic.", bounded⟩, .active, .high, some 4⟩
  checked := by intro a h; cases h; decide

def encodedVersion (id : Nat) : Version where
  Answer := Fin 11
  state := ⟨⟨id, "Produce a Fin 11 answer with its bound in the type.", "Choose a bounded answer.",
    "Exact natural arithmetic.", encoded⟩, .active, .high, some ⟨4, by decide⟩⟩
  checked := fun _ _ => trivial

def initial : Ledger :=
  ⟨fun id => if id = 0 then some oldVersion else none, [0], [], [], []⟩

def replaceEvent : Event where
  before := oldVersion
  after := encodedVersion 1
  proposal := encodeProposal
  certificate := encode_certified
  admission := .replace trivial encoding rfl
  ready := fun _ => ⟨⟨4, by decide⟩, rfl⟩

theorem replace_allowed : RefinementHistory.Admissible initial replaceEvent := by
  constructor <;> rfl

theorem initial_coherent : Coherent initial := by
  constructor
  · intro id v found
    by_cases h : id = 0
    · have eq : oldVersion = v := Option.some.inj (by simpa [initial, h] using found)
      subst v
      exact h.symm
    · simp [initial, h] at found
  · intro id member
    have eq : id = 0 := by simpa [initial] using member
    subst id
    exact ⟨oldVersion, rfl⟩
  · intro id member; cases member
  · intro edge member; cases member
  · intro event member; cases member

def laterProposal : Proposal encoded encoded :=
  ⟨"Retain the exact answer representation under a fresh version ID.", True, id⟩
theorem later_certified : Certified laterProposal := ⟨fun _ _ h => h⟩

def laterEvent : Event where
  before := encodedVersion 1
  after := encodedVersion 3
  proposal := laterProposal
  certificate := later_certified
  admission := .replace trivial (AnswerIso.identity encoded) rfl
  ready := fun _ => ⟨⟨4, by decide⟩, rfl⟩

theorem later_allowed : RefinementHistory.Admissible (commit initial replaceEvent) laterEvent := by
  constructor <;> rfl

def finalLedger : Ledger := commit (commit initial replaceEvent) laterEvent

theorem two_step_path : RefinementHistory.Evolution initial finalLedger :=
  .step (.step (.refl initial) replaceEvent replace_allowed) laterEvent later_allowed

theorem two_step_history_coherent : Coherent finalLedger :=
  evolution_preserves_coherent two_step_path initial_coherent

theorem original_version_survives : finalLedger.versions 0 = some oldVersion :=
  evolution_preserves_versions two_step_path rfl

abbrev concreteAnswer : Question Unit := ⟨fun _ => True⟩
def implementationProposal : Proposal bounded concreteAnswer :=
  ⟨"Use the fixed concrete answer four for the bounded-number contract.", True, fun _ => 4⟩
theorem implementation_certified : Certified implementationProposal :=
  ⟨fun _ _ _ => by change (4 : Nat) ≤ 10; decide⟩

def concreteVersion : Version where
  Answer := Unit
  state := ⟨⟨1, "The fixed-answer implementation.", "Choose a bounded answer.",
    "The Unit code denotes four.", concreteAnswer⟩, .active, .high, some ()⟩
  checked := fun _ _ => trivial

def implementationEvent : Event where
  before := oldVersion
  after := concreteVersion
  proposal := implementationProposal
  certificate := implementation_certified
  admission := .implement trivial
  ready := fun _ => ⟨(), rfl⟩

def alternativeEvent : Event :=
  { implementationEvent with admission := .alternative trivial, ready := fun h => Bool.noConfusion h }

/-- A single implementation solves the old contract but does not preserve its solution space. -/
theorem implementation_is_not_representation_equivalence : ¬ Nonempty (AnswerIso bounded concreteAnswer) := by
  rintro ⟨iso⟩
  have same : iso.forward.map 0 = iso.forward.map 1 := Subsingleton.elim _ _
  have impossible : (0 : Nat) = 1 :=
    iso_forward_injective_on_answers iso (by decide) (by decide) same
  contradiction

abbrev allBits : Bool → Prop := fun _ => True
abbrev justFalse : Bool → Prop := fun b => b = false
abbrev bitSpec (b : Bool) (_ : Unit) : Prop := b = false
abbrev broad : Question Unit := under allBits bitSpec
abbrev narrow : Question Unit := under justFalse bitSpec
def restriction := restrictedProposal justFalse allBits bitSpec
theorem restriction_certified : Certified restriction := restrictedProposal_certified _ _ _

theorem narrow_has_answer : HasAnswer narrow := ⟨(), fun _ h => h⟩
theorem broad_has_no_answer : NoAnswer broad := by
  rintro ⟨_, h⟩
  exact Bool.noConfusion (h true trivial)

theorem coverage_is_false : ¬ restriction.assumptions := by
  intro h
  exact Bool.noConfusion (h true trivial)

theorem certified_restriction_cannot_hide (a : Admission restriction restriction_certified) :
    a.disposition.hidesOld ≠ true := refuted_assumptions_cannot_hide a coverage_is_false

def broadVersion : Version where
  Answer := Unit
  state := ⟨⟨0, "Every Boolean is false.", "Test a universal claim.", "All Booleans.", broad⟩,
    .active, .high, none⟩
  checked := by intro a h; cases h
def narrowVersion : Version where
  Answer := Unit
  state := ⟨⟨1, "Every allowed Boolean is false.", "Investigate a restricted claim.",
    "Only false is admitted.", narrow⟩, .active, .high, some ()⟩
  checked := by intro a h; cases h; exact fun _ hb => hb
def branchEvent : Event where
  before := broadVersion
  after := narrowVersion
  proposal := restriction
  certificate := restriction_certified
  admission := .branch
  ready := fun h => Bool.noConfusion h
def branchInitial : Ledger :=
  ⟨fun id => if id = 0 then some broadVersion else none, [0], [], [], []⟩

/-- Refining a state type requires preserving its defining property. -/
abbrev small (n : Nat) : Prop := n ≤ 2
def boundedIncrement (n : Nat) := min (n + 1) 2
theorem boundedIncrement_closed : ∀ n, small n → small (boundedIncrement n) :=
  fun _ _ => Nat.min_le_right _ _
def boundedIncrementRefined := refinedOperation small boundedIncrement boundedIncrement_closed
theorem bounded_operation_refines : OperationRefines Subtype.val boundedIncrement boundedIncrementRefined :=
  refined_operation_commutes small boundedIncrement boundedIncrement_closed

theorem ordinary_successor_has_no_commuting_lift :
    ¬ ∃ g : {n // small n} → {n // small n}, OperationRefines Subtype.val Nat.succ g := by
  rintro ⟨g, hg⟩
  have impossible := commuting_lift_requires_preservation small Nat.succ g hg 2 (by decide)
  change 3 ≤ 2 at impossible
  omega

def checks : List (String × Bool) :=
  [ ("refinement: replacement selects the new representation",
      (commit initial replaceEvent).current == [1])
  , ("refinement: the original remains in the version archive",
      ((commit initial replaceEvent).versions 0).isSome)
  , ("refinement: implementation retains the old specification",
      (commit initial implementationEvent).specifications == [0])
  , ("refinement: an alternative retains both active versions",
      (commit initial alternativeEvent).current == [1, 0])
  , ("refinement: a conditional branch keeps the broad question active",
      (commit branchInitial branchEvent).current == [1, 0])
  , ("refinement: a two-step change retains the full event and dependency chains",
      finalLedger.events.length == 2 && finalLedger.dependencies == [(3, 1), (1, 0)])
  , ("refinement: bounded type operation saturates at its boundary",
      (boundedIncrementRefined ⟨2, by decide⟩).val == 2) ]

end Thinker.RefinementExamples
