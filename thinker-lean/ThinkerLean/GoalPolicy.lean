import Std

/-! Executable reference for the seven-method goal-selection policy.
Input interpretation and evidence truth are external obligations. The theorems
below concern the defined policy, not its Python implementation or filesystem.
The oracle executable supports differential checking of the two implementations.
-/
namespace Thinker.GoalPolicy

inductive Fact where
  | source | region | frontier | choice | binding | method | universal
  deriving DecidableEq, BEq, Repr

inductive Evidence where
  | unknown | positive | negative | conflict
  deriving DecidableEq, BEq, Repr

inductive Goal where
  | select | nonempty | verify
  deriving DecidableEq, BEq, Repr

inductive Decision where
  | step (fact : Fact) | complete | unresolved | blocked
  deriving DecidableEq, BEq, Repr

def allFacts : List Fact := [.source, .region, .frontier, .choice, .binding, .method, .universal]

def rank : List Fact := [.source, .binding, .choice, .frontier, .method, .region, .universal]

def prerequisites : Fact → List Fact
  | .source => []
  | .region | .frontier => [.source]
  | .choice => [.frontier]
  | .binding => [.region]
  | .method => [.binding]
  | .universal => [.method]

abbrev State := Fact → Evidence
abbrev Literal := Fact × Bool

def known (s : State) (l : Literal) : Bool :=
  if l.2 then decide (s l.1 = .positive) else decide (s l.1 = .negative)

def routes : Goal → List (List Literal)
  | .select => [[(.choice, true)]]
  | .nonempty => [[(.region, true)], [(.region, false)]]
  | .verify => [[(.region, true), (.universal, true)],
                [(.region, true), (.universal, false)]]

def complete (s : State) (g : Goal) : Bool :=
  (routes g).any fun r => r.all (known s)

def roots (s : State) (g : Goal) (f : Fact) : Bool :=
  (routes g).any fun r =>
    !(r.any fun l => known s (l.1, !l.2)) &&
    r.any (fun l => l.1 == f && !(known s l))

def expand (s : State) (needed : Fact → Bool) (f : Fact) : Bool :=
  needed f || allFacts.any fun op => needed op &&
    !((prerequisites op).any fun p => known s (p, false)) &&
    (prerequisites op).contains f && !(known s (f, true))

/-- Materialize seven values so closure rounds do not repeatedly expand closures. -/
structure Cache where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  g : Bool
  h : Bool

def tabulate (f : Fact → Bool) : Cache :=
  ⟨f .source, f .region, f .frontier, f .choice, f .binding, f .method, f .universal⟩

def Cache.read (t : Cache) : Fact → Bool
  | .source => t.a | .region => t.b | .frontier => t.c | .choice => t.d
  | .binding => t.e | .method => t.g | .universal => t.h

theorem tabulate_preserves_values (f : Fact → Bool) (x : Fact) : (tabulate f).read x = f x := by
  cases x <;> rfl

def close (s : State) : Nat → (Fact → Bool) → Fact → Bool
  | 0, needed => needed
  | n+1, needed => close s n (tabulate (expand s needed)).read

/-- Seven rounds cover the fixed seven-node acyclic method catalogue. -/
def needed (s : State) (g : Goal) : Fact → Bool := close s 7 (roots s g)

def eligible (s : State) (g : Goal) (attempted available : Fact → Bool) (op : Fact) : Bool :=
  needed s g op && (prerequisites op).all (fun p => known s (p, true)) &&
    !(attempted op) && available op

def first (ok : Fact → Bool) : List Fact → Option Fact
  | [] => none
  | f :: fs => if ok f then some f else first ok fs

def decideNext (s : State) (g : Goal) (attempted available : Fact → Bool) : Decision :=
  if allFacts.any (fun f => s f == .conflict) then .blocked
  else if complete s g then .complete
  else match first (eligible s g attempted available) rank with
    | some f => .step f
    | none => .unresolved

theorem unknown_is_not_support (s : State) (f : Fact) (h : s f = .unknown) (b : Bool) :
    known s (f, b) = false := by
  cases b <;> simp [known, h]

theorem conflicting_is_not_support (s : State) (f : Fact) (h : s f = .conflict) (b : Bool) :
    known s (f, b) = false := by
  cases b <;> simp [known, h]

theorem expansion_retains_needed (s : State) (n : Fact → Bool) (f : Fact)
    (h : n f = true) : expand s n f = true := by
  simp [expand, h]

theorem closure_retains_needed (s : State) (n : Fact → Bool) (f : Fact)
    (fuel : Nat) (h : n f = true) : close s fuel n f = true := by
  induction fuel generalizing n with
  | zero => exact h
  | succ k ih =>
    apply ih (tabulate (expand s n)).read
    simpa only [tabulate_preserves_values] using expansion_retains_needed s n f h

theorem first_selected_eligible (ok : Fact → Bool) (xs : List Fact) (f : Fact)
    (h : first ok xs = some f) : ok f = true := by
  induction xs with
  | nil => simp [first] at h
  | cons x xs ih =>
    simp only [first] at h
    split at h
    next yes => cases Option.some.inj h; exact yes
    next _ => exact ih h

theorem selected_has_eligible_contract (s : State) (g : Goal)
    (attempted available : Fact → Bool) (f : Fact)
    (h : decideNext s g attempted available = .step f) :
    eligible s g attempted available f = true := by
  simp only [decideNext] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases hf : first (eligible s g attempted available) rank with
      | none => simp [hf] at h
      | some selected =>
        simp only [hf, Decision.step.injEq] at h
        subst selected
        exact first_selected_eligible _ _ _ hf

theorem selected_is_relevant (s : State) (g : Goal)
    (attempted available : Fact → Bool) (f : Fact)
    (h : decideNext s g attempted available = .step f) : needed s g f = true := by
  have e := selected_has_eligible_contract s g attempted available f h
  simp only [eligible, Bool.and_eq_true] at e
  exact e.1.1.1

theorem selected_has_premises (s : State) (g : Goal)
    (attempted available : Fact → Bool) (f : Fact)
    (h : decideNext s g attempted available = .step f) :
    ∀ p ∈ prerequisites f, known s (p, true) = true := by
  have e := selected_has_eligible_contract s g attempted available f h
  simp only [eligible, Bool.and_eq_true, List.all_eq_true] at e
  exact e.1.1.2

theorem selected_is_available_and_unattempted (s : State) (g : Goal)
    (attempted available : Fact → Bool) (f : Fact)
    (h : decideNext s g attempted available = .step f) :
    available f = true ∧ attempted f = false := by
  have e := selected_has_eligible_contract s g attempted available f h
  simp only [eligible, Bool.and_eq_true] at e
  refine ⟨e.2, ?_⟩
  cases hA : attempted f <;> simp_all

theorem missing_premise_prevents_selection (s : State) (g : Goal)
    (attempted available : Fact → Bool) (f p : Fact)
    (member : p ∈ prerequisites f) (missing : known s (p, true) = false) :
    decideNext s g attempted available ≠ .step f := by
  intro h
  have yes := selected_has_premises s g attempted available f h p member
  simp [missing] at yes

theorem verification_completion_requires_nonempty (s : State)
    (h : complete s .verify = true) : known s (.region, true) = true := by
  simp only [complete, routes, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h <;> exact h.1

theorem verification_completion_requires_answer (s : State)
    (h : complete s .verify = true) :
    known s (.universal, true) = true ∨ known s (.universal, false) = true := by
  simp only [complete, routes, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem empty_region_cannot_complete_verification (s : State) (h : s .region = .negative) :
    complete s .verify = false := by
  simp [complete, routes, known, h]

theorem missing_answer_cannot_complete_verification (s : State) (h : s .universal = .unknown) :
    complete s .verify = false := by
  simp [complete, routes, known, h]

theorem selection_completion_requires_unique_choice (s : State)
    (h : complete s .select = true) : known s (.choice, true) = true := by
  simpa [complete, routes] using h

/-- Equal observed scores cannot strictly dominate one another. -/
def Dominates {ι : Type} (score : Nat → ι → Int) (a b : Nat) : Prop :=
  (∀ i, score b i ≤ score a i) ∧ ∃ i, score b i < score a i

theorem equal_scores_do_not_dominate {ι : Type} (score : Nat → ι → Int)
    (a b : Nat) (same : ∀ i, score a i = score b i) : ¬ Dominates score a b := by
  intro h
  obtain ⟨i, strict⟩ := h.2
  rw [same i] at strict
  exact (Int.lt_irrefl _) strict

theorem dominance_is_transitive {ι : Type} (score : Nat → ι → Int)
    (a b c : Nat) (ab : Dominates score a b) (bc : Dominates score b c) :
    Dominates score a c := by
  refine ⟨fun i => Int.le_trans (bc.1 i) (ab.1 i), ?_⟩
  obtain ⟨i, hi⟩ := ab.2
  exact ⟨i, Int.lt_of_le_of_lt (bc.1 i) hi⟩

def uniqueChoice {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

theorem unique_choice_requires_singleton {α : Type} (xs : List α) (x : α)
    (h : uniqueChoice xs = some x) : xs = [x] := by
  cases xs with
  | nil => simp [uniqueChoice] at h
  | cons a rest =>
    cases rest with
    | nil => simpa [uniqueChoice] using h
    | cons b rest => simp [uniqueChoice] at h

structure Session (Request Event : Type) where
  request : Request
  history : List Event

def appendEvent {R E : Type} (s : Session R E) (e : E) : Session R E :=
  { s with history := s.history ++ [e] }

def continueWith {R E : Type} (s : Session R E) (events : List E) : Session R E :=
  { s with history := s.history ++ events }

theorem continuation_keeps_request {R E : Type} (s : Session R E) (events : List E) :
    (continueWith s events).request = s.request := rfl

theorem continuation_keeps_history_prefix {R E : Type} (s : Session R E) (events : List E) :
    (continueWith s events).history = s.history ++ events := rfl

theorem continuations_compose {R E : Type} (s : Session R E) (a b : List E) :
    continueWith (continueWith s a) b = continueWith s (a ++ b) := by
  cases s
  simp [continueWith, List.append_assoc]

structure Branch (R E : Type) where
  parent : Session R E
  child : Session R E

def fork {R E : Type} (parent : Session R E) (request : R) : Branch R E :=
  ⟨parent, ⟨request, []⟩⟩

theorem fork_preserves_exact_parent {R E : Type} (s : Session R E) (request : R) :
    (fork s request).parent = s := rfl

theorem fork_does_not_transfer_answers {R E : Type} (s : Session R E) (request : R) :
    (fork s request).child.history = [] := rfl

def factIndex : Fact → Nat
  | .source => 0 | .region => 1 | .frontier => 2 | .choice => 3
  | .binding => 4 | .method => 5 | .universal => 6

def decodeState (code : Nat) : State := fun f =>
  match (code / 4 ^ factIndex f) % 4 with
  | 0 => .unknown | 1 => .positive | 2 => .negative | _ => .conflict

def flag (mask : Nat) (f : Fact) : Bool := (mask / 2 ^ factIndex f) % 2 == 1

def oracle (goal state attempted available : Nat) : Nat :=
  let g := if goal == 0 then Goal.select else if goal == 1 then .nonempty else .verify
  match decideNext (decodeState state) g (flag attempted) (flag available) with
  | .step f => factIndex f
  | .complete => 7
  | .unresolved => 8
  | .blocked => 9

def checks : List (String × Bool) := [
  ("empty knowledge starts with source", oracle 0 0 0 127 == 0),
  ("same source knowledge, selection needs frontier", oracle 0 1 1 127 == 2),
  ("same source knowledge, feasibility needs region", oracle 1 1 1 127 == 1),
  ("negative region answers feasibility", oracle 1 9 0 127 == 7),
  ("negative region does not complete verification", oracle 2 9 0 127 == 8),
  ("unavailable source does not authorize a check", oracle 0 0 0 126 == 8),
  ("conflicting evidence blocks selection", oracle 0 3 0 127 == 9)]

end Thinker.GoalPolicy
