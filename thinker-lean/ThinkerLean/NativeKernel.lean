import Std

/-! Reusable executable journal kernel. Concrete handlers must prove the
executeSound premise for their actual implementation. IO is outside this layer. -/
namespace Thinker.NativeKernel

variable {C K P R : Type}

structure Machine (C K P R : Type) where
  guard : C → Nat → K → P → Bool
  execute : C → K → P → Except String (K × R)

structure Entry (K P R : Type) where
  before : K
  proposal : P
  result : Except String (K × R)

structure State (C K P R : Type) where
  context : C
  knowledge : K
  revision : Nat
  history : List (Entry K P R)

def accepted (result : Except String (K × R)) : Bool :=
  match result with | .ok _ => true | .error _ => false

def initial (context : C) (knowledge : K) : State C K P R :=
  ⟨context, knowledge, 0, []⟩

def decide (m : Machine C K P R) (s : State C K P R) (p : P) :
    Except String (K × R) :=
  if m.guard s.context s.revision s.knowledge p then m.execute s.context s.knowledge p
  else .error "precondition_failed"

def step (m : Machine C K P R) (s : State C K P R) (p : P) : State C K P R :=
  let result := decide m s p
  { context := s.context
    knowledge := match result with | .ok (k, _) => k | .error _ => s.knowledge
    revision := s.revision + if accepted result then 1 else 0
    history := s.history ++ [⟨s.knowledge, p, result⟩] }

def Invariant (good : C → K → Prop) (replyValid : C → K → R → Prop)
    (s : State C K P R) : Prop :=
  good s.context s.knowledge ∧
  (∀ e ∈ s.history, ∀ k r, e.result = .ok (k, r) →
    good s.context k ∧ replyValid s.context e.before r) ∧
  s.revision = (s.history.filter (fun e => accepted e.result)).length

theorem accepted_execute (m : Machine C K P R) (s : State C K P R)
    (p : P) (k : K) (r : R) (h : decide m s p = .ok (k, r)) :
    m.guard s.context s.revision s.knowledge p = true ∧
      m.execute s.context s.knowledge p = .ok (k, r) := by
  unfold decide at h
  split at h
  next yes => exact ⟨yes, h⟩
  next _ => contradiction

theorem step_preserves_context (m : Machine C K P R) (s : State C K P R) (p : P) :
    (step m s p).context = s.context := rfl

theorem step_history (m : Machine C K P R) (s : State C K P R) (p : P) :
    (step m s p).history = s.history ++ [⟨s.knowledge, p, decide m s p⟩] := rfl

theorem step_attempt_count (m : Machine C K P R) (s : State C K P R) (p : P) :
    (step m s p).history.length = s.history.length + 1 := by simp [step]

theorem rejected_unchanged (m : Machine C K P R) (s : State C K P R)
    (p : P) (error : String) (h : decide m s p = .error error) :
    (step m s p).knowledge = s.knowledge ∧ (step m s p).revision = s.revision := by
  simp [step, h, accepted]

theorem initial_invariant (good : C → K → Prop) (replyValid : C → K → R → Prop)
    (c : C) (k : K) (h : good c k) :
    Invariant good replyValid (initial c k : State C K P R) := by
  simp [Invariant, initial, h]

theorem step_preserves_invariant (m : Machine C K P R)
    (good : C → K → Prop) (replyValid : C → K → R → Prop)
    (executeSound : ∀ c k p k' r, good c k → m.execute c k p = .ok (k', r) →
      good c k' ∧ replyValid c k r)
    (s : State C K P R) (p : P) (hs : Invariant good replyValid s) :
    Invariant good replyValid (step m s p) := by
  rcases hs with ⟨hk, hh, hn⟩
  have sound : ∀ k r, decide m s p = .ok (k, r) →
      good s.context k ∧ replyValid s.context s.knowledge r := by
    intro k r h
    exact executeSound _ _ _ _ _ hk (accepted_execute m s p k r h).2
  refine ⟨?_, ?_, ?_⟩
  · cases h : decide m s p with
    | error e => simpa [step, h] using hk
    | ok pair => simpa [step, h] using (sound pair.1 pair.2 h).1
  · intro e he k r h
    have mem : e ∈ s.history ∨ e = ⟨s.knowledge, p, decide m s p⟩ := by
      simpa [step] using he
    rcases mem with old | new
    · exact hh e old k r h
    · subst e
      exact sound k r h
  · cases h : decide m s p <;> simp [step, h, accepted, List.filter_append, hn]

def run (m : Machine C K P R) (s : State C K P R) : List P → State C K P R
  | [] => s
  | p :: ps => run m (step m s p) ps

theorem run_preserves_context (m : Machine C K P R) (s : State C K P R) (ps : List P) :
    (run m s ps).context = s.context := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih (step m s p)).trans (step_preserves_context m s p)

theorem run_preserves_invariant (m : Machine C K P R)
    (good : C → K → Prop) (replyValid : C → K → R → Prop)
    (executeSound : ∀ c k p k' r, good c k → m.execute c k p = .ok (k', r) →
      good c k' ∧ replyValid c k r)
    (s : State C K P R) (ps : List P) (hs : Invariant good replyValid s) :
    Invariant good replyValid (run m s ps) := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    exact ih (step m s p) (step_preserves_invariant m good replyValid executeSound s p hs)

end Thinker.NativeKernel
