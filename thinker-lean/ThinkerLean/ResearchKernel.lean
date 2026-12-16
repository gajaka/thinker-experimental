import Std

/-! A reference model of the shared research gate and composite completion.
This does not prove Python correspondence, domain-checker correctness or the
quality of the supplied research operations. Costs and relevance are inputs.+-/
namespace Thinker.ResearchKernel

structure Literal (α : Type) where
  fact : α
  positive : Bool

def Truth {α : Type} (meaning : α → Prop) (l : Literal α) : Prop :=
  if l.positive then meaning l.fact else ¬ meaning l.fact

structure Operation (α : Type) where
  requires : List (Literal α)
  relevant : Bool
  unattempted : Bool
  registered : Bool

def eligible {α : Type} (known : Literal α → Bool) (op : Operation α) : Bool :=
  op.relevant && op.unattempted && op.registered && op.requires.all known

def choose {α : Type} (known : Literal α → Bool) : List (Operation α) → Option (Operation α)
  | [] => none
  | op :: rest => if eligible known op then some op else choose known rest

def complete {α : Type} (known : Literal α → Bool) (routes : List (List (Literal α))) : Bool :=
  routes.any (fun route => !route.isEmpty && route.all known)

theorem selected_is_eligible {α : Type} (known : Literal α → Bool)
    (ops : List (Operation α)) (op : Operation α) (h : choose known ops = some op) :
    eligible known op = true := by
  induction ops with
  | nil => simp [choose] at h
  | cons first rest ih =>
    simp only [choose] at h
    split at h
    next yes => cases Option.some.inj h; exact yes
    next _ => exact ih h

theorem eligible_has_all_premises {α : Type} (known : Literal α → Bool)
    (op : Operation α) (h : eligible known op = true) :
    ∀ l ∈ op.requires, known l = true := by
  simp only [eligible, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

theorem missing_premise_blocks {α : Type} (known : Literal α → Bool)
    (op : Operation α) (l : Literal α) (member : l ∈ op.requires) (missing : known l = false) :
    eligible known op = false := by
  cases h : eligible known op
  · rfl
  · have yes := eligible_has_all_premises known op h l member
    simp [missing] at yes

theorem completion_uses_one_whole_route {α : Type} (known : Literal α → Bool)
    (routes : List (List (Literal α))) (h : complete known routes = true) :
    ∃ route ∈ routes, route ≠ [] ∧ ∀ l ∈ route, known l = true := by
  simp only [complete, List.any_eq_true, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨route, member, nonempty, all⟩ := h
  refine ⟨route, member, ?_, all⟩
  intro empty
  simp [empty] at nonempty

theorem completion_sound_under_checked_support {α : Type}
    (known : Literal α → Bool) (meaning : α → Prop)
    (sound : ∀ l, known l = true → Truth meaning l)
    (routes : List (List (Literal α))) (h : complete known routes = true) :
    ∃ route ∈ routes, route ≠ [] ∧ ∀ l ∈ route, Truth meaning l := by
  obtain ⟨route, member, nonempty, all⟩ := completion_uses_one_whole_route known routes h
  exact ⟨route, member, nonempty, fun l hl => sound l (all l hl)⟩

theorem incomplete_evidence_is_not_completion {α : Type}
    (known : Literal α → Bool) (routes : List (List (Literal α)))
    (missing : ∀ route ∈ routes, ∃ l ∈ route, known l = false) :
    complete known routes = false := by
  cases h : complete known routes
  · rfl
  · obtain ⟨route, member, _, all⟩ := completion_uses_one_whole_route known routes h
    obtain ⟨l, hl, no⟩ := missing route member
    have yes := all l hl
    simp [no] at yes

end Thinker.ResearchKernel
