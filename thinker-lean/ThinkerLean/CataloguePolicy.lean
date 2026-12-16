import ThinkerLean.MethodContract

/-! Finite, data-supplied catalogues with arbitrary fact and method names.
The closure is computed for a bounded finite vocabulary. The selection laws
below use the computed relevance set; no optimal-interest or general liveness
claim is made. Wire validation and Python correspondence remain separate. -/
namespace Thinker.CataloguePolicy
open MethodContract
abbrev Literal := ResearchKernel.Literal

def known {α : Type} [DecidableEq α] (s : Snapshot α) (l : Literal α) : Bool :=
  s.facts.any fun f => decide (f.id = l.fact) &&
    if l.positive then !f.positive.isEmpty && f.negative.isEmpty
    else !f.negative.isEmpty && f.positive.isEmpty

def roots {α : Type} [DecidableEq α] (s : Snapshot α)
    (routes : List (List (Literal α))) : List α :=
  (routes.filter fun r => !(r.any fun l => known s ⟨l.fact, !l.positive⟩)).flatMap
    (fun r => (r.filter fun l => !(known s l)).map (·.fact))

def add {α : Type} [DecidableEq α] (xs : List α) (x : α) : List α :=
  if x ∈ xs then xs else xs ++ [x]

def touches {α : Type} [DecidableEq α] (m : Method α) (needed : List α) : Bool :=
  (m.writes ++ m.contributes).any fun x => decide (x ∈ needed)

def closeRound {α : Type} [DecidableEq α] (s : Snapshot α)
    (methods : List (Method α)) (needed : List α) : List α :=
  methods.foldl (fun n m =>
    if touches m n && !(m.requires.any fun l => known s ⟨l.fact, !l.positive⟩)
    then m.requires.foldl (fun acc l => if known s l then acc else add acc l.fact) n
    else n) needed

def close {α : Type} [DecidableEq α] (s : Snapshot α) (methods : List (Method α)) :
    Nat → List α → List α
  | 0, needed => needed
  | n+1, needed => close s methods n (closeRound s methods needed)

def eligible {α : Type} [DecidableEq α] (s : Snapshot α) (needed : List α)
    (attempted available : String → Bool) (m : Method α) : Bool :=
  ResearchKernel.eligible (known s)
    ⟨m.requires, touches m needed, !(attempted m.id), available m.id⟩

def choose {α : Type} [DecidableEq α] (s : Snapshot α) (needed : List α)
    (attempted available : String → Bool) : List (Method α) → Option (Method α)
  | [] => none
  | m :: rest => if eligible s needed attempted available m then some m
                else choose s needed attempted available rest

theorem selected_contract {α : Type} [DecidableEq α] (s : Snapshot α) (needed : List α)
    (attempted available : String → Bool) (ms : List (Method α)) (m : Method α)
    (h : choose s needed attempted available ms = some m) :
    m ∈ ms ∧ eligible s needed attempted available m = true := by
  induction ms with
  | nil => simp [choose] at h
  | cons first rest ih =>
    simp only [choose] at h
    split at h
    next yes => cases Option.some.inj h; exact ⟨List.mem_cons_self, yes⟩
    next _ =>
      obtain ⟨member, yes⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ member, yes⟩

theorem selected_requires_supported_premises {α : Type} [DecidableEq α]
    (s : Snapshot α) (needed : List α) (attempted available : String → Bool)
    (ms : List (Method α)) (m : Method α)
    (h : choose s needed attempted available ms = some m) :
    ∀ l ∈ m.requires, known s l = true := by
  exact ResearchKernel.eligible_has_all_premises (known s) _ (selected_contract s needed attempted available ms m h).2

theorem selected_is_relevant_available_and_unattempted {α : Type} [DecidableEq α]
    (s : Snapshot α) (needed : List α) (attempted available : String → Bool)
    (ms : List (Method α)) (m : Method α)
    (h : choose s needed attempted available ms = some m) :
    touches m needed = true ∧ attempted m.id = false ∧ available m.id = true := by
  have e := (selected_contract s needed attempted available ms m h).2
  simp only [eligible, ResearchKernel.eligible, Bool.and_eq_true] at e
  exact ⟨e.1.1.1, by simpa using e.1.1.2, e.1.2⟩

theorem missing_premise_blocks_selection {α : Type} [DecidableEq α]
    (s : Snapshot α) (needed : List α) (attempted available : String → Bool)
    (ms : List (Method α)) (m : Method α) (l : Literal α)
    (member : l ∈ m.requires) (missing : known s l = false) :
    choose s needed attempted available ms ≠ some m := by
  intro yes
  have supported := selected_requires_supported_premises s needed attempted available ms m yes l member
  simp [missing] at supported

theorem no_choice_means_no_eligible_method {α : Type} [DecidableEq α]
    (s : Snapshot α) (needed : List α) (attempted available : String → Bool)
    (ms : List (Method α)) (h : choose s needed attempted available ms = none) :
    ∀ m ∈ ms, eligible s needed attempted available m = false := by
  induction ms with
  | nil => simp
  | cons first rest ih =>
    simp only [choose] at h
    split at h
    next _ => contradiction
    next no =>
      intro m member
      rcases List.mem_cons.mp member with eq | tail
      · subst m; simpa using no
      · exact ih h m tail

def kindRank : Kind → Nat | .derive => 0 | .expand => 1 | .check => 2

def rank {α : Type} (methods : List (Method α)) : List (Method α) :=
  methods.mergeSort fun a b =>
    if kindRank a.kind != kindRank b.kind then kindRank a.kind < kindRank b.kind
    else if a.cost != b.cost then a.cost < b.cost
    else compare a.id b.id != Ordering.gt

inductive Decision where
  | step (id : String) | complete | unresolved | blocked
  deriving DecidableEq, Repr

def decideNext {α : Type} [DecidableEq α] (s : Snapshot α) (routes : List (List (Literal α)))
    (methods : List (Method α)) (attempted available : String → Bool)
    (criteriaMatches rejected : Bool) : Decision :=
  if rejected || s.facts.any (fun f => !f.positive.isEmpty && !f.negative.isEmpty) then .blocked
  else if ResearchKernel.complete (known s) routes then
    if criteriaMatches then .complete else .unresolved
  else
    let needed := close s methods s.facts.length (roots s routes)
    match choose s needed attempted available (rank methods) with
    | some m => .step m.id
    | none => .unresolved

end Thinker.CataloguePolicy
