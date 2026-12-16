import ThinkerLean

def main : IO Unit := do
  let checks := Thinker.Examples.demoChecks ++ Thinker.InformationExamples.checks ++
    Thinker.FiniteInformation.checks ++ Thinker.SubalgebraExamples.checks ++
    Thinker.RefinementExamples.checks ++ Thinker.GoalPolicy.checks ++ Thinker.MethodContractExamples.checks ++
    Thinker.StepValueBounds.checks ++ Thinker.EvidenceReduction.Examples.checks
  for (label, passed) in checks do
    IO.println s!"{if passed then "PASS" else "FAIL"}: {label}"
    unless passed do
      throw (IO.userError s!"Example failed: {label}")
  IO.println s!"Checked {checks.length} executable examples."
