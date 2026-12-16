import ThinkerLean.Refinement
import ThinkerLean.Lifecycle

namespace Thinker.RefinementHistory
open Refinement

universe u

/-- Versions may have different answer types. Recorded answers carry their
actual contract proof; an unanswered version is represented by none. -/
structure Version where
  Answer : Type u
  state : ResearchState Answer
  checked : Sound state

def Version.id (v : Version) : Nat := v.state.artifact.id

/-- Exact versions, the four-part contract and routing evidence travel together. -/
structure Event where
  before : Version.{u}
  after : Version.{u}
  proposal : Proposal before.state.artifact.contract after.state.artifact.contract
  certificate : Certified proposal
  admission : Admission proposal certificate
  ready : admission.disposition.hidesOld = true → ∃ b, after.state.answer = some b

theorem event_recovers_answer (e : Event) (h : e.admission.disposition.hidesOld = true) :
    ∃ b, e.after.state.answer = some b ∧
      e.before.state.artifact.contract.accepts (e.proposal.recover b) := by
  obtain ⟨b, hb⟩ := e.ready h
  exact ⟨b, hb, hiding_preserves_usable_answer e.admission h b (e.after.checked b hb)⟩

theorem unanswered_target_cannot_hide (e : Event) (missing : e.after.state.answer = none) :
    e.admission.disposition.hidesOld ≠ true := by
  intro hides
  obtain ⟨b, hb⟩ := e.ready hides
  rw [missing] at hb
  contradiction

structure Ledger where
  versions : Nat → Option Version.{u}
  current : List Nat
  specifications : List Nat
  dependencies : List (Nat × Nat)
  events : List Event.{u}

def Admissible (l : Ledger) (e : Event) : Prop :=
  l.versions e.before.id = some e.before ∧ l.versions e.after.id = none

def nextCurrent (l : Ledger) (e : Event) : List Nat :=
  e.after.id :: if e.admission.disposition.hidesOld then
    l.current.filter (fun id => id != e.before.id)
  else l.current

/-- A view update never deletes archive entries or old dependency edges.
The event log is newest-first, retaining the previous log as its exact tail. -/
def commit (l : Ledger) (e : Event) : Ledger where
  versions id := if id = e.after.id then some e.after else l.versions id
  current := nextCurrent l e
  specifications := if e.admission.disposition = .implement then
    e.before.id :: l.specifications else l.specifications
  dependencies := (e.after.id, e.before.id) :: l.dependencies
  events := e :: l.events

theorem new_lookup (l : Ledger) (e : Event) : (commit l e).versions e.after.id = some e.after := by
  simp [commit]

theorem preserves_existing {l : Ledger} {e : Event} (h : Admissible l e)
    {id : Nat} {v : Version} (old : l.versions id = some v) :
    (commit l e).versions id = some v := by
  have different : id ≠ e.after.id := by
    intro eq
    rw [eq, h.2] at old
    contradiction
  simp [commit, different, old]

theorem source_lookup {l : Ledger} {e : Event} (h : Admissible l e) :
    (commit l e).versions e.before.id = some e.before := preserves_existing h h.1

theorem fresh_ids_differ {l : Ledger} {e : Event} (h : Admissible l e) :
    e.before.id ≠ e.after.id := by
  intro same
  have old := h.1
  rw [same, h.2] at old
  contradiction

theorem recorded_answers_sound (l : Ledger) {id : Nat} {v : Version}
    (_present : l.versions id = some v) {a : v.Answer} (ha : v.state.answer = some a) :
    v.state.artifact.contract.accepts a := v.checked a ha

theorem new_is_current (l : Ledger) (e : Event) : e.after.id ∈ (commit l e).current := by
  simp [commit, nextCurrent]

theorem current_after_iff (l : Ledger) (e : Event) (id : Nat) :
    id ∈ (commit l e).current ↔
      id = e.after.id ∨ (id ∈ l.current ∧
        (e.admission.disposition.hidesOld = true → id ≠ e.before.id)) := by
  cases h : e.admission.disposition.hidesOld <;>
    simp [commit, nextCurrent, h, List.mem_filter]

theorem unrelated_current_unchanged (l : Ledger) (e : Event) (id : Nat)
    (notNew : id ≠ e.after.id) (notOld : id ≠ e.before.id) :
    id ∈ (commit l e).current ↔ id ∈ l.current := by
  rw [current_after_iff]
  simp [notNew, notOld]

theorem source_current_iff {l : Ledger} {e : Event} (h : Admissible l e)
    (active : e.before.id ∈ l.current) :
    e.before.id ∈ (commit l e).current ↔ e.admission.disposition.hidesOld = false := by
  rw [current_after_iff]
  simp [fresh_ids_differ h, active]

theorem old_becomes_specification (l : Ledger) (e : Event)
    (h : e.admission.disposition = .implement) :
    e.before.id ∈ (commit l e).specifications := by
  simp [commit, h]

theorem specifications_retained (l : Ledger) (e : Event) {id : Nat}
    (h : id ∈ l.specifications) : id ∈ (commit l e).specifications := by
  simp only [commit]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem dependency_added (l : Ledger) (e : Event) :
    (e.after.id, e.before.id) ∈ (commit l e).dependencies := by simp [commit]

theorem dependencies_retained (l : Ledger) (e : Event) {edge : Nat × Nat}
    (h : edge ∈ l.dependencies) : edge ∈ (commit l e).dependencies :=
  List.mem_cons_of_mem _ h

theorem history_tail (l : Ledger) (e : Event) : (commit l e).events.tail = l.events := rfl

/-- Referential integrity of the current view, required specifications,
dependency edges and exact version bindings of every event. -/
structure Coherent (l : Ledger) : Prop where
  ids : ∀ id v, l.versions id = some v → v.id = id
  current : ∀ id, id ∈ l.current → ∃ v, l.versions id = some v
  specifications : ∀ id, id ∈ l.specifications → ∃ v, l.versions id = some v
  dependencies : ∀ edge, edge ∈ l.dependencies →
    (∃ v, l.versions edge.1 = some v) ∧ (∃ v, l.versions edge.2 = some v)
  events : ∀ e, e ∈ l.events →
    l.versions e.before.id = some e.before ∧ l.versions e.after.id = some e.after

theorem commit_preserves_coherent {l : Ledger} {e : Event}
    (hl : Coherent l) (allowed : Admissible l e) : Coherent (commit l e) := by
  constructor
  · intro id v found
    by_cases same : id = e.after.id
    · have eq : e.after = v := Option.some.inj (by simpa [commit, same] using found)
      subst v
      exact same.symm
    · exact hl.ids id v (by simpa [commit, same] using found)
  · intro id active
    rcases (current_after_iff l e id).mp active with new | ⟨old, _⟩
    · subst id
      exact ⟨e.after, new_lookup l e⟩
    · obtain ⟨v, hv⟩ := hl.current id old
      exact ⟨v, preserves_existing allowed hv⟩
  · intro id required
    change id ∈ (if e.admission.disposition = .implement then
      e.before.id :: l.specifications else l.specifications) at required
    split at required
    · rcases List.mem_cons.mp required with new | old
      · subst id
        exact ⟨e.before, source_lookup allowed⟩
      · obtain ⟨v, hv⟩ := hl.specifications id old
        exact ⟨v, preserves_existing allowed hv⟩
    · obtain ⟨v, hv⟩ := hl.specifications id required
      exact ⟨v, preserves_existing allowed hv⟩
  · intro edge member
    rcases List.mem_cons.mp member with new | old
    · subst edge
      exact ⟨⟨e.after, new_lookup l e⟩, ⟨e.before, source_lookup allowed⟩⟩
    · obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := hl.dependencies edge old
      exact ⟨⟨v, preserves_existing allowed hv⟩, ⟨w, preserves_existing allowed hw⟩⟩
  · intro event member
    rcases List.mem_cons.mp member with new | old
    · subst event
      exact ⟨source_lookup allowed, new_lookup l e⟩
    · obtain ⟨hb, ha⟩ := hl.events event old
      exact ⟨preserves_existing allowed hb, preserves_existing allowed ha⟩

/-- Proof-directed ledger evolution; it is not the Python journal implementation. -/
inductive Evolution : Ledger.{u} → Ledger.{u} → Prop where
  | refl (l) : Evolution l l
  | step {start current} (path : Evolution start current) (e : Event)
      (allowed : Admissible current e) : Evolution start (commit current e)

theorem evolution_preserves_versions {start finish : Ledger} (path : Evolution start finish)
    {id : Nat} {v : Version} (h : start.versions id = some v) : finish.versions id = some v := by
  induction path with
  | refl => exact h
  | step _ _ allowed ih => exact preserves_existing allowed ih

theorem evolution_preserves_coherent {start finish : Ledger} (path : Evolution start finish)
    (h : Coherent start) : Coherent finish := by
  induction path with
  | refl => exact h
  | step _ _ allowed ih => exact commit_preserves_coherent ih allowed

theorem evolution_preserves_dependencies {start finish : Ledger} (path : Evolution start finish)
    {edge : Nat × Nat} (h : edge ∈ start.dependencies) : edge ∈ finish.dependencies := by
  induction path with
  | refl => exact h
  | step _ e _ ih => exact dependencies_retained _ e ih

theorem evolution_preserves_specifications {start finish : Ledger} (path : Evolution start finish)
    {id : Nat} (h : id ∈ start.specifications) : id ∈ finish.specifications := by
  induction path with
  | refl => exact h
  | step _ e _ ih => exact specifications_retained _ e ih

theorem evolution_preserves_history {start finish : Ledger} (path : Evolution start finish) :
    ∃ newer, finish.events = newer ++ start.events := by
  induction path with
  | refl => exact ⟨[], rfl⟩
  | step _ e _ ih =>
    obtain ⟨newer, hp⟩ := ih
    exact ⟨e :: newer, by simp only [commit, List.cons_append, hp]⟩

end Thinker.RefinementHistory
