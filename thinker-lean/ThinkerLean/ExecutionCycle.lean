import ThinkerLean.FiniteInformation
import ThinkerLean.RecordChecker

/-! An executable admission/transition kernel for a first native research cycle.
The supported handler compares explicit finite answer maps. Rider assessments
are supplied inputs; their semantic quality and physical model coverage are
not inferred from their flags. IO and decoding live in a separate module. -/
namespace Thinker.ExecutionCycle

abbrev Relation := FiniteInformation.Comparison

structure Row where
  world : String
  left : List String
  right : List String
  deriving Repr, DecidableEq

structure Spec where
  id : String
  meaning : String
  purpose : String
  context : String
  assumptions : List String
  rows : List Row
  deriving Repr, DecidableEq

def evaluate (spec : Spec) : Option Relation :=
  FiniteInformation.compare spec.rows Row.left Row.right

def Accepts (spec : Spec) (r : Relation) : Prop :=
  spec.rows ≠ [] ∧
    FiniteInformation.Meaning (fun w => w ∈ spec.rows) Row.left Row.right r

theorem evaluate_correct (spec : Spec) (r : Relation) :
    evaluate spec = some r ↔ Accepts spec r :=
  FiniteInformation.compare_correct spec.rows Row.left Row.right r

/-- Legacy external review record, retained for journal compatibility.
The native catalogue engine additionally enforces computed FourRiders reports. -/
structure Assessment where
  decision : String
  note : String
  deriving Repr, DecidableEq

structure Riders where
  question : Assessment
  assumptions : Assessment
  insight : Assessment
  justification : Assessment
  deriving Repr, DecidableEq

def Riders.flags (r : Riders) : Review :=
  ⟨r.question.decision == "admit", r.assumptions.decision == "admit",
   r.insight.decision == "admit", r.justification.decision == "admit"⟩

def Riders.notesPresent (r : Riders) : Bool :=
  [r.question, r.assumptions, r.insight, r.justification].all
    (fun a => !a.note.trimAscii.toString.isEmpty)

structure Proposal where
  baseRevision : Nat
  target : String
  context : String
  assumptions : List String
  skill : String
  operation : String
  reason : String
  before : Riders
  after : Riders
  claimed : Option Relation
  deriving Repr, DecidableEq

inductive Rejection where
  | guards | emptyDomain | incorrectClaim
  deriving Repr, DecidableEq

inductive Decision where
  | accepted (relation : Relation)
  | rejected (reason : Rejection)
  deriving Repr, DecidableEq

def Decision.accepted? : Decision → Bool
  | .accepted _ => true
  | .rejected _ => false

structure Entry where
  proposal : Proposal
  decision : Decision
  deriving Repr, DecidableEq

structure State where
  spec : Spec
  revision : Nat
  answer : Option Relation
  history : List Entry
  deriving Repr, DecidableEq

def initial (spec : Spec) : State := ⟨spec, 0, none, []⟩

/-- Each item is a separate failure report, not a proof of natural-language meaning. -/
def guardChecks (s : State) (p : Proposal) : List (String × Bool) :=
  [("base revision", p.baseRevision == s.revision),
   ("target identity", p.target == s.spec.id),
   ("context", p.context == s.spec.context),
   ("assumptions", p.assumptions == s.spec.assumptions),
   ("supported skill", p.skill == "thinker-question"),
   ("supported operation", p.operation == "compare"),
   ("question remains open", s.answer.isNone),
   ("selection reason", !p.reason.trimAscii.toString.isEmpty),
   ("both Four Riders reviews", gate p.before.flags p.after.flags),
   ("before review notes", p.before.notesPresent),
   ("after review notes", p.after.notesPresent)]

def guards (s : State) (p : Proposal) : Bool :=
  (guardChecks s p).all Prod.snd

def failedGuards (s : State) (p : Proposal) : List String :=
  ((guardChecks s p).filter (fun pair => !pair.2)).map Prod.fst

def decideProposal (s : State) (p : Proposal) : Decision :=
  if guards s p then
    match evaluate s.spec with
    | none => .rejected .emptyDomain
    | some r =>
      if p.claimed = none ∨ p.claimed = some r then .accepted r
      else .rejected .incorrectClaim
  else .rejected .guards

/-- One actual executable transition, including rejected attempts in history. -/
def step (s : State) (p : Proposal) : State :=
  let decision := decideProposal s p
  { spec := s.spec
    revision := s.revision + if decision.accepted? then 1 else 0
    answer := match decision with
      | .accepted r => some r
      | .rejected _ => s.answer
    history := s.history ++ [⟨p, decision⟩] }

def AnswerSound (s : State) : Prop :=
  ∀ r, s.answer = some r → Accepts s.spec r

def EntrySound (spec : Spec) (entry : Entry) : Prop :=
  ∀ r, entry.decision = .accepted r → Accepts spec r

def Invariant (s : State) : Prop :=
  AnswerSound s ∧
  (∀ entry ∈ s.history, EntrySound s.spec entry) ∧
  s.revision = (s.history.filter (fun e => e.decision.accepted?)).length

theorem accepted_computed {s : State} {p : Proposal} {r : Relation}
    (h : decideProposal s p = .accepted r) :
    guards s p = true ∧ evaluate s.spec = some r := by
  unfold decideProposal at h
  split at h
  next hg =>
    split at h
    next he => simp at h
    next value he =>
      split at h
      next _ => cases h; exact ⟨hg, he⟩
      next _ => simp at h
  next _ => simp at h

theorem accepted_sound {s : State} {p : Proposal} {r : Relation}
    (h : decideProposal s p = .accepted r) : Accepts s.spec r :=
  (evaluate_correct s.spec r).mp (accepted_computed h).2

theorem accepted_requires_checks {s : State} {p : Proposal} {r : Relation}
    (h : decideProposal s p = .accepted r) :
    ∀ check ∈ guardChecks s p, check.2 = true := by
  have hg := (accepted_computed h).1
  exact List.all_eq_true.mp hg

theorem accepted_requires_scope {s : State} {p : Proposal} {r : Relation}
    (h : decideProposal s p = .accepted r) :
    p.target = s.spec.id ∧ p.context = s.spec.context ∧
      p.assumptions = s.spec.assumptions := by
  have hg := (accepted_computed h).1
  simp only [guards, guardChecks, List.all_cons, List.all_nil,
    Bool.and_eq_true, beq_iff_eq] at hg
  exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩

theorem accepted_requires_reviews {s : State} {p : Proposal} {r : Relation}
    (h : decideProposal s p = .accepted r) :
    gate p.before.flags p.after.flags = true := by
  have checks := accepted_requires_checks h
  exact checks ("both Four Riders reviews", gate p.before.flags p.after.flags)
    (by simp [guardChecks])

theorem step_preserves_spec (s : State) (p : Proposal) :
    (step s p).spec = s.spec := rfl

theorem step_appends_history (s : State) (p : Proposal) :
    (step s p).history = s.history ++ [⟨p, decideProposal s p⟩] := rfl

theorem step_attempt_count (s : State) (p : Proposal) :
    (step s p).history.length = s.history.length + 1 := by
  simp [step]

theorem rejected_preserves_answer_and_revision (s : State) (p : Proposal)
    (reason : Rejection) (h : decideProposal s p = .rejected reason) :
    (step s p).answer = s.answer ∧ (step s p).revision = s.revision := by
  simp [step, h, Decision.accepted?]

theorem accepted_updates_answer_and_revision (s : State) (p : Proposal)
    (r : Relation) (h : decideProposal s p = .accepted r) :
    (step s p).answer = some r ∧ (step s p).revision = s.revision + 1 := by
  simp [step, h, Decision.accepted?]

theorem initial_invariant (spec : Spec) : Invariant (initial spec) := by
  simp [Invariant, AnswerSound, initial]

theorem step_preserves_invariant {s : State} (hs : Invariant s) (p : Proposal) :
    Invariant (step s p) := by
  rcases hs with ⟨ha, hh, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r h
    cases hd : decideProposal s p with
    | accepted value =>
      simp only [step, hd] at h
      cases h
      exact accepted_sound (s := s) (p := p) hd
    | rejected reason =>
      exact ha r (by simpa [step, hd] using h)
  · intro entry he
    have mem : entry ∈ s.history ∨ entry = ⟨p, decideProposal s p⟩ := by
      simpa [step] using he
    rcases mem with old | new
    · exact hh entry old
    · subst entry
      intro r h
      exact accepted_sound (s := s) (p := p) h
  · cases hd : decideProposal s p <;>
      simp [step, hd, List.filter_append, Decision.accepted?, hr]

def run (s : State) : List Proposal → State
  | [] => s
  | p :: rest => run (step s p) rest

theorem run_preserves_invariant {s : State} (hs : Invariant s) (ps : List Proposal) :
    Invariant (run s ps) := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih => exact ih (step_preserves_invariant hs p)

theorem run_preserves_spec (s : State) (ps : List Proposal) :
    (run s ps).spec = s.spec := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih (step s p)).trans (step_preserves_spec s p)

theorem replay_invariant (spec : Spec) (ps : List Proposal) :
    Invariant (run (initial spec) ps) :=
  run_preserves_invariant (initial_invariant spec) ps

theorem replay_answer_sound (spec : Spec) (ps : List Proposal) (r : Relation)
    (h : (run (initial spec) ps).answer = some r) : Accepts spec r := by
  have hs := (replay_invariant spec ps).1 r h
  simpa [run_preserves_spec, initial] using hs

end Thinker.ExecutionCycle
