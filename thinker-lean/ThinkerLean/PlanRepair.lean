import ThinkerLean.PlanRepairModel
import ThinkerLean.InterfaceRepair

/-! Bridge from the native finite interface checker to the parametric plan
contract. This verifies the mathematical transition, not the Python journal. -/
namespace Thinker.InterfaceRepair

structure Problem where
  rows : List Row
  width : Nat
  contextId : String

def planSemantics : PlanRepair.Semantics Problem (List Nat) (Row × Row) Nat where
  valid p cols := Sufficient p.rows cols
  witnesses p cols w := witnessValid p.rows cols w.1 w.2 = true
  certificate p bound := ∀ r ∈ p.rows, r.target ≤ bound
  refutes p cols w h := witness_refutes p.rows cols w.1 w.2 h
  extendsView _ old new := ∃ suffix, new = old ++ suffix

abbrev Plan := PlanRepair.State Problem (List Nat) (Row × Row) Nat

theorem checked_result_admits_step (s : Plan) (cols : List Nat)
    (known : cols ∈ s.questions) (passed : sufficient s.problem.rows cols = true) :
    PlanRepair.Step planSemantics s (PlanRepair.verify s cols) :=
  .verified s cols known ((sufficient_correct _ _).mp passed)

theorem checked_witness_admits_step (s : Plan) (cols : List Nat) (w : Row × Row)
    (known : cols ∈ s.questions) (checked : witnessValid s.problem.rows cols w.1 w.2 = true) :
    PlanRepair.Step planSemantics s (PlanRepair.refute s cols w) :=
  .refuted s cols w known checked

def proposedInterfaces (s : Plan) (cols : List Nat) : List (List Nat) :=
  extensions s.problem.rows s.problem.width (s.obstructions.map Prod.snd) cols

theorem generated_proposals_admit_step (s : Plan) (cols : List Nat)
    (failed : cols ∈ s.rejected) :
    PlanRepair.Step planSemantics s (PlanRepair.propose s cols (proposedInterfaces s cols)) := by
  apply PlanRepair.Step.proposed s cols _ failed
  intro candidate h
  obtain ⟨i, hi⟩ := extension_keeps_columns _ _ _ _ _ h
  exact ⟨[i], hi⟩

theorem generated_proposal_rejects_old_obstruction (s : Plan) (cols candidate : List Nat)
    (generated : candidate ∈ proposedInterfaces s cols) (w : Row × Row)
    (known : w ∈ s.obstructions.map Prod.snd) :
    witnessValid s.problem.rows candidate w.1 w.2 = false := by
  have screened : blocked s.problem.rows (s.obstructions.map Prod.snd) candidate = false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp generated).2
  by_cases h : witnessValid s.problem.rows candidate w.1 w.2 = true
  · have yes : blocked s.problem.rows (s.obstructions.map Prod.snd) candidate = true :=
      List.any_eq_true.mpr ⟨w, known, h⟩
    rw [screened] at yes
    contradiction
  · exact Bool.eq_false_iff.mpr h

theorem generated_proposal_separates_witness (s : Plan) (cols candidate : List Nat)
    (generated : candidate ∈ proposedInterfaces s cols) (w : Row × Row)
    (known : w ∈ s.obstructions.map Prod.snd)
    (valid : witnessValid s.problem.rows cols w.1 w.2 = true) :
    project candidate w.1 ≠ project candidate w.2 := by
  have parts : w.1 ∈ s.problem.rows ∧ w.2 ∈ s.problem.rows ∧
      project cols w.1 = project cols w.2 ∧ w.1.target ≠ w.2.target := by
    simpa [witnessValid, obstructs, Bool.and_eq_true, and_assoc, beq_iff_eq] using valid
  intro same
  have stillBad : witnessValid s.problem.rows candidate w.1 w.2 = true := by
    simp [witnessValid, obstructs, parts.1, parts.2.1, same, parts.2.2.2]
  rw [generated_proposal_rejects_old_obstruction s cols candidate generated w known] at stillBad
  contradiction

theorem extension_preserves_old_observation (cols extra : List Nat) (a b : Row)
    (same : project (cols ++ extra) a = project (cols ++ extra) b) :
    project cols a = project cols b := by
  have kept := congrArg (fun xs : List Nat => xs.take cols.length) same
  simpa [project] using kept

/-- A finite decoder actually computes the target from the checked interface. -/
def decode : List Row → List Nat → List Nat → Nat
  | [], _, _ => 0
  | a :: rest, cols, view =>
      if project cols a = view then a.target else decode rest cols view

theorem sufficient_decodes (rows : List Row) (cols : List Nat)
    (sound : Sufficient rows cols) (r : Row) (member : r ∈ rows) :
    decode rows cols (project cols r) = r.target := by
  induction rows with
  | nil => simp at member
  | cons a rest ih =>
      by_cases same : project cols a = project cols r
      · simpa [decode, same] using sound a (by simp) r member same
      · have inside : r ∈ rest := by
          rcases List.mem_cons.mp member with eq | old
          · subst r; exact (same rfl).elim
          · exact old
        have restricted : Sufficient rest cols :=
          fun x hx y hy eq => sound x (by simp [hx]) y (by simp [hy]) eq
        simpa [decode, same] using ih restricted inside

theorem accepted_answer_reconstructs (s : Plan) (hs : PlanRepair.Sound planSemantics s)
    (cols : List Nat) (accepted : cols ∈ s.accepted) :
    ∀ r ∈ s.problem.rows, decode s.problem.rows cols (project cols r) = r.target :=
  sufficient_decodes _ _ (hs.2.1 cols accepted)

theorem reconstruction_survives_replanning {s t : Plan}
    (path : PlanRepair.Steps planSemantics s t) (hs : PlanRepair.Sound planSemantics s)
    (cols : List Nat) (old : cols ∈ s.accepted) :
    ∀ r ∈ t.problem.rows, decode t.problem.rows cols (project cols r) = r.target :=
  accepted_answer_reconstructs t (PlanRepair.steps_sound path hs) cols
    (PlanRepair.steps_preserve_accepted path cols old)

/-- A concrete boundary: separating the retained witness is not full sufficiency. -/
def bitRows : List Row :=
  [⟨"0", [0, 0, 0], 0⟩, ⟨"1", [0, 1, 0], 1⟩,
   ⟨"2", [0, 0, 1], 2⟩, ⟨"3", [0, 1, 1], 3⟩]

theorem screened_proposal_can_still_be_false :
    [0, 1] ∈ extensions bitRows 3 [(bitRows[0], bitRows[1])] [0] ∧
    sufficient bitRows [0, 1] = false := by decide

theorem joint_bit_interface_is_sufficient : sufficient bitRows [0, 1, 2] = true := by decide

def initialBitPlan : Plan where
  problem := ⟨bitRows, 3, "exact-two-bit-target"⟩
  core := [3]
  questions := [[0]]
  accepted := []
  rejected := []
  obstructions := []
  history := []
  revision := 0

def firstFailure : Plan := PlanRepair.refute initialBitPlan [0] (bitRows[0], bitRows[1])
def firstProposal : Plan := PlanRepair.propose firstFailure [0] (proposedInterfaces firstFailure [0])
def secondFailure : Plan := PlanRepair.refute firstProposal [0, 1] (bitRows[0], bitRows[2])
def secondProposal : Plan :=
  PlanRepair.propose secondFailure [0, 1] (proposedInterfaces secondFailure [0, 1])
def finalBitPlan : Plan := PlanRepair.verify secondProposal [0, 1, 2]

theorem initial_bit_plan_sound : PlanRepair.Sound planSemantics initialBitPlan := by
  simp [PlanRepair.Sound, initialBitPlan, planSemantics, bitRows]

/-- An authored kernel-checked trace, independent of the recorded Python run.
Each transition premise is discharged by the actual finite checker. -/
theorem two_failures_admitted_path : PlanRepair.Steps planSemantics initialBitPlan finalBitPlan := by
  apply PlanRepair.Steps.cons (checked_witness_admits_step initialBitPlan [0]
    (bitRows[0], bitRows[1]) (by decide) (by decide))
  apply PlanRepair.Steps.cons (generated_proposals_admit_step firstFailure [0] (by decide))
  apply PlanRepair.Steps.cons (checked_witness_admits_step firstProposal [0, 1]
    (bitRows[0], bitRows[2]) (by decide) (by decide))
  apply PlanRepair.Steps.cons (generated_proposals_admit_step secondFailure [0, 1] (by decide))
  apply PlanRepair.Steps.cons (checked_result_admits_step secondProposal [0, 1, 2]
    (by decide) joint_bit_interface_is_sufficient)
  exact .refl _

theorem two_failures_reach_justified_answer :
    PlanRepair.Sound planSemantics finalBitPlan ∧
    PlanRepair.SameContext initialBitPlan finalBitPlan ∧
    ∀ r ∈ bitRows, decode bitRows [0, 1, 2] (project [0, 1, 2] r) = r.target := by
  have sound := PlanRepair.steps_sound two_failures_admitted_path initial_bit_plan_sound
  exact ⟨sound, PlanRepair.steps_context two_failures_admitted_path,
    accepted_answer_reconstructs finalBitPlan sound [0, 1, 2] (by decide)⟩

end Thinker.InterfaceRepair
