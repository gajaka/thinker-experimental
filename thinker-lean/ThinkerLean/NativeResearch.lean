import ThinkerLean.NativeKernel
import ThinkerLean.NativeObservation

/-! Native composition of three typed handlers and a deliberately bounded
planner. Selection is by declared catalogue order, not optimal research value. -/
namespace Thinker.NativeResearch
open NativeObservation

structure Proposal where
  baseRevision : Nat
  target : String
  context : String
  assumptions : List String
  skill : String
  operation : String
  reason : String
  before : ExecutionCycle.Riders
  after : ExecutionCycle.Riders
  action : Action
  deriving Repr, DecidableEq

def descriptor : Action → String × String
  | .compare _ => ("thinker-question", "compare")
  | .record _ => ("thinker-record-observation", "record")
  | .establish _ => ("thinker-establish-answer", "establish")

def guardChecks (study : Study) (revision : Nat) (k : Knowledge) (p : Proposal) :
    List (String × Bool) :=
  [("base revision", p.baseRevision == revision),
   ("target identity", p.target == study.question.id),
   ("context", p.context == study.question.context),
   ("assumptions", p.assumptions == study.question.assumptions),
   ("typed skill", p.skill == (descriptor p.action).1),
   ("typed operation", p.operation == (descriptor p.action).2),
   ("question remains open", k.answer.isNone),
   ("selection reason", !p.reason.trimAscii.toString.isEmpty),
   ("both Four Riders reviews", gate p.before.flags p.after.flags),
   ("before review notes", p.before.notesPresent),
   ("after review notes", p.after.notesPresent)]

def guards (study : Study) (revision : Nat) (k : Knowledge) (p : Proposal) : Bool :=
  (guardChecks study revision k p).all Prod.snd

def machine : NativeKernel.Machine Study Knowledge Proposal Reply :=
  ⟨guards, fun study k p => execute study k p.action⟩

abbrev State := NativeKernel.State Study Knowledge Proposal Reply
def initial (study : Study) : State := NativeKernel.initial study NativeObservation.initial
def step : State → Proposal → State := NativeKernel.step machine
def run : State → List Proposal → State := NativeKernel.run machine
def Invariant (s : State) : Prop := NativeKernel.Invariant Good ReplyValid s

theorem initial_invariant (study : Study) (h : study.question.rows ≠ []) :
    Invariant (initial study) :=
  NativeKernel.initial_invariant Good ReplyValid study NativeObservation.initial
    (initial_good study h)

theorem step_preserves_invariant (s : State) (p : Proposal) (h : Invariant s) :
    Invariant (step s p) :=
  NativeKernel.step_preserves_invariant machine Good ReplyValid
    (fun c k p k' r hk he => execute_sound c k p.action k' r hk he) s p h

theorem run_preserves_invariant (s : State) (ps : List Proposal) (h : Invariant s) :
    Invariant (run s ps) :=
  NativeKernel.run_preserves_invariant machine Good ReplyValid
    (fun c k p k' r hk he => execute_sound c k p.action k' r hk he) s ps h

theorem run_preserves_study (s : State) (ps : List Proposal) :
    (run s ps).context = s.context := NativeKernel.run_preserves_context machine s ps

theorem rejected_preserves_knowledge (s : State) (p : Proposal) (error : String)
    (h : NativeKernel.decide machine s p = .error error) :
    (step s p).knowledge = s.knowledge ∧ (step s p).revision = s.revision :=
  NativeKernel.rejected_unchanged machine s p error h

theorem accepted_guard_checks (s : State) (p : Proposal) (k : Knowledge) (r : Reply)
    (h : NativeKernel.decide machine s p = .ok (k, r)) :
    ∀ check ∈ guardChecks s.context s.revision s.knowledge p, check.2 = true := by
  have hg := (NativeKernel.accepted_execute machine s p k r h).1
  exact List.all_eq_true.mp hg

def informative (study : Study) (k : Knowledge) (probe : Nat) : Bool :=
  (active study k).any fun x => (active study k).any fun y =>
    x.left[probe]? != y.left[probe]?

def eligible (study : Study) (k : Knowledge) (probe : Nat) : Bool :=
  study.available.contains probe && (probe < study.probes.length) &&
  !(k.observations.any (fun o => o.probe == probe)) && informative study k probe

inductive Plan where
  | done
  | establish
  | requestProbe (probe : Nat)
  | unresolved
  deriving Repr, DecidableEq

def plan (study : Study) (k : Knowledge) : Plan :=
  if k.answer.isSome then .done
  else if (commonAnswer (active study k)).isSome then .establish
  else match study.available.find? (eligible study k) with
    | some probe => .requestProbe probe
    | none => .unresolved

theorem selected_probe_eligible (study : Study) (k : Knowledge) (probe : Nat)
    (h : plan study k = .requestProbe probe) :
    probe ∈ study.available ∧ eligible study k probe = true := by
  unfold plan at h
  split at h
  next _ => contradiction
  next _ =>
    split at h
    next _ => contradiction
    next _ =>
      split at h
      next p hp =>
        cases h
        exact ⟨List.mem_of_find?_eq_some hp, List.find?_some hp⟩
      next _ => contradiction

theorem informative_has_witnesses (study : Study) (k : Knowledge) (probe : Nat)
    (h : informative study k probe = true) :
    ∃ x ∈ active study k, ∃ y ∈ active study k, x.left[probe]? ≠ y.left[probe]? := by
  simpa [informative, List.any_eq_true] using h

theorem selected_probe_has_witnesses (study : Study) (k : Knowledge) (probe : Nat)
    (h : plan study k = .requestProbe probe) :
    ∃ x ∈ active study k, ∃ y ∈ active study k, x.left[probe]? ≠ y.left[probe]? := by
  have he := (selected_probe_eligible study k probe h).2
  have hi : informative study k probe = true := (Bool.and_eq_true_iff.mp he).2
  exact informative_has_witnesses study k probe hi

theorem planned_establish_has_consensus (study : Study) (k : Knowledge)
    (h : plan study k = .establish) : ∃ answer, Consensus (active study k) answer := by
  unfold plan at h
  split at h
  next _ => contradiction
  next _ =>
    split at h
    next yes =>
      cases hc : commonAnswer (active study k) with
      | none => simp [hc] at yes
      | some a => exact ⟨a, (commonAnswer_correct _ a).mp hc⟩
    next _ => split at h <;> contradiction

/-- A selected informative observation excludes at least one previously possible
world, even when it leaves the set of possible target answers unchanged. -/
theorem selected_observation_excludes_world (study : Study) (k : Knowledge)
    (o : Observation) (h : plan study k = .requestProbe o.probe) :
    ∃ world ∈ active study k, world ∉ active study (afterObservation k o) := by
  rcases selected_probe_has_witnesses study k o.probe h with ⟨x, hx, y, hy, diff⟩
  have exclude : ∀ w ∈ active study k, w.left[o.probe]? ≠ some o.value →
      w ∉ active study (afterObservation k o) := by
    intro w _ ne mem
    rw [active_after_observation] at mem
    have eq := (List.mem_filter.mp mem).2
    simp [agrees] at eq
    exact ne eq
  by_cases eq : x.left[o.probe]? = some o.value
  · refine ⟨y, hy, exclude y hy ?_⟩
    intro ey
    exact diff (eq.trans ey.symm)
  · exact ⟨x, hx, exclude x hx eq⟩

theorem selected_observation_strictly_reduces_domain (study : Study) (k : Knowledge)
    (o : Observation) (h : plan study k = .requestProbe o.probe) :
    (active study (afterObservation k o)).length < (active study k).length := by
  rcases selected_observation_excludes_world study k o h with ⟨world, hw, lost⟩
  rw [active_after_observation]
  have le := List.length_filter_le (agrees o) (active study k)
  have ne : ((active study k).filter (agrees o)).length ≠ (active study k).length := by
    intro eq
    have all := List.length_filter_eq_length_iff.mp eq
    apply lost
    rw [active_after_observation]
    exact List.mem_filter.mpr ⟨hw, all world hw⟩
  omega

/-- End-to-end logical boundary: the actual world and accurate reports are
premises. The selected model alone cannot prove those premises. -/
theorem run_answer_correct (study : Study) (ps : List Proposal)
    (nonempty : study.question.rows ≠ []) (world : ExecutionCycle.Row)
    (covered : world ∈ study.question.rows)
    (truthful : ∀ o ∈ (run (initial study) ps).knowledge.observations,
      world.left[o.probe]? = some o.value)
    (answer : List String) (answered : (run (initial study) ps).knowledge.answer = some answer) :
    world.right = answer := by
  have good := (run_preserves_invariant (initial study) ps
    (initial_invariant study nonempty)).1
  have context := run_preserves_study (initial study) ps
  change (run (initial study) ps).context = study at context
  rw [context] at good
  exact answer_correct_for_truthful_world study _ good world covered truthful answer answered

end Thinker.NativeResearch
