import ThinkerLean.Information

namespace Thinker.InformationExamples
open Information

abbrev World := Fin 4
abbrev allWorlds : World → Prop := fun _ => True
abbrev noKnowledge : World → Unit := fun _ => ()
abbrev power (w : World) := decide (w.val ≥ 2)
abbrev clock (w : World) := w.val % 2 == 1
abbrev boot (w : World) := power w && clock w
abbrev parity (w : World) := power w != clock w


theorem renamed_answers_are_not_new_information :
    SameInformation allWorlds power (fun w => !(power w)) := by decide

theorem power_and_clock_are_incomparable :
    ¬ Determines allWorlds power clock ∧ ¬ Determines allWorlds clock power := by decide

theorem power_can_help_without_settling_boot :
    GoalProgress allWorlds noKnowledge power boot ∧
    ¬ Determines allWorlds (joint noKnowledge power) boot := by decide

theorem clock_stays_new_when_power_is_absent :
    NewDistinction (fun w => power w = false) noKnowledge clock ∧
    ¬ GoalProgress (fun w => power w = false) noKnowledge clock boot := by decide

theorem clock_settles_boot_when_power_is_present :
    Determines (fun w => power w = true) clock boot := by decide

theorem no_immediate_progress_can_hide_joint_value :
    ¬ GoalProgress allWorlds noKnowledge power parity ∧
    ¬ GoalProgress allWorlds noKnowledge clock parity ∧
    GoalProgress allWorlds noKnowledge (joint power clock) parity ∧
    Determines allWorlds (joint power clock) parity := by decide

theorem equivalence_on_restriction_need_not_extend :
    SameInformation (fun w => power w = true) clock boot ∧
    ¬ SameInformation allWorlds clock boot := by decide

def checks : List (String × Bool) :=
  [ ("renaming preserves information", decide (SameInformation allWorlds power (fun w => !(power w))))
  , ("new information need not help the current goal",
      decide (NewDistinction (fun w => power w = false) noKnowledge clock ∧
        ¬ GoalProgress (fun w => power w = false) noKnowledge clock boot))
  , ("questions with no individual progress can help jointly",
      decide (¬ GoalProgress allWorlds noKnowledge power parity ∧
        GoalProgress allWorlds noKnowledge (joint power clock) parity))
  , ("restricted equivalence does not imply global equivalence",
      decide (¬ SameInformation allWorlds clock boot)) ]

end Thinker.InformationExamples
