import ThinkerLean.FourRiders

/-! Prepared regression controls, not an independently discovered research path. -/
namespace Thinker.FourRidersExamples
open FourRiders MethodContract
set_option Elab.async false

def q : Question := ⟨"Q", "Does the target hold?", "Distinguish the two target outcomes.",
  "finite-v1", ["premise", "target"], [[⟨"target", true⟩], [⟨"target", false⟩]]⟩
def initial : Snapshot String := ⟨"finite-v1",
  [⟨"premise", "Required premise for the cheaper target method.", false, [], []⟩,
   ⟨"target", "The target property in this supplied model.", false, [], []⟩]⟩
def supported : Snapshot String := { initial with facts :=
  [⟨"premise", "Required premise for the cheaper target method.", false, ["checked-premise"], []⟩,
   ⟨"target", "The target property in this supplied model.", false, [], []⟩] }
def negativeTarget : Snapshot String := { supported with facts :=
  [⟨"premise", "Required premise for the cheaper target method.", false, ["checked-premise"], []⟩,
   ⟨"target", "The target property in this supplied model.", false, [], ["counterexample"]⟩] }
def outcomes : List Outcome := [.progress, .negative, .inconclusive, .failure]
def premise : Method String := ⟨"premise-check", [], ["premise"], [], .check, 1, outcomes⟩
def target : Method String := ⟨"target-check", [⟨"premise",true⟩], ["target"], [], .check, 2, outcomes⟩
def direct : Method String := ⟨"direct-check", [], ["target"], [], .check, 10, outcomes⟩
def methods : List (Method String) := [direct, target, premise]
def needed : List String := ["target", "premise"]
def review (s : Snapshot String) (m : Method String) : Before :=
  reviewBefore q s ["Only the declared finite model."] needed
    (fun _ => false) (fun _ => true) methods m

theorem preferred_initial_step : (review initial premise).admitted = true := by decide_cbv
theorem alternatives_are_retained : (review initial premise).insight.alternatives.length = 3 := by decide_cbv
theorem missing_premise_is_visible :
    ((review initial target).assumptions.missing.map (·.fact)) = ["premise"] := by decide_cbv
theorem unsupported_step_rejected : (review initial target).admitted = false := by decide_cbv
theorem arbitrary_more_expensive_choice_rejected : (review initial direct).admitted = false := by decide_cbv

def nextReview : Before := reviewBefore q supported [] ["target"]
  (fun id => id == "premise-check") (fun _ => true) methods target
theorem new_evidence_changes_recommendation :
    nextReview.insight.recommended = some "target-check" ∧ nextReview.admitted = true := by decide_cbv

-- Cache effect-contract decisions in the kernel before computing text/report fields.
-- This avoids expanding the full Decidable proof inside the CBV report evaluator.
theorem noChangeValid : checkResult premise initial initial .progress = true := by decide
theorem progressValid : checkResult premise initial supported .progress = true := by decide
theorem unknownValid : checkResult premise initial initial .inconclusive = true := by decide
theorem fabricatedFailureInvalid : checkResult premise initial supported .failure = false := by decide
theorem negativeValid : checkResult target supported negativeTarget .negative = true := by decide

theorem progress_without_evidence_rejected :
    (reviewAfter q [] needed premise initial initial .progress).admitted = false := by
  simp only [reviewAfter, After.admitted, After.checks, inspectEvidenceResult, noChangeValid]
  decide_cbv
theorem real_progress_admitted :
    (reviewAfter q [] needed premise initial supported .progress).admitted = true := by
  simp only [reviewAfter, After.admitted, After.checks, inspectEvidenceResult, progressValid]
  decide_cbv
theorem progress_does_not_answer_unresolved_target :
    (reviewAfter q [] needed premise initial supported .progress).question.completed = false := by decide
theorem inconclusive_attempt_preserves_open_question :
    (reviewAfter q [] needed premise initial initial .inconclusive).admitted = true ∧
    (reviewAfter q [] needed premise initial initial .inconclusive).question.completed = false := by
  simp only [reviewAfter, After.admitted, After.checks, inspectEvidenceResult, unknownValid]
  decide_cbv
theorem failed_attempt_cannot_smuggle_evidence :
    (reviewAfter q [] needed premise initial supported .failure).admitted = false := by
  simp only [reviewAfter, After.admitted, After.checks, inspectEvidenceResult, fabricatedFailureInvalid]
  decide_cbv
theorem negative_result_is_a_real_answer_to_this_question :
    (reviewAfter q [] ["target"] target supported negativeTarget .negative).admitted = true ∧
    (inspectQuestion q negativeTarget).completed = true := by
  simp only [reviewAfter, After.admitted, After.checks, inspectEvidenceResult, negativeValid]
  decide_cbv
theorem negative_result_does_not_prove_positive_target :
    (inspectQuestion { q with answerRoutes := [[⟨"target",true⟩]] } negativeTarget).completed = false := by decide_cbv
theorem empty_answer_contract_rejected :
    passes (inspectQuestion { q with answerRoutes := [] } initial).checks = false := by decide_cbv
theorem changed_scope_rejected :
    passes (inspectQuestion { q with scope := "other" } initial).checks = false := by decide_cbv

end Thinker.FourRidersExamples
