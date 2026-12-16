import ThinkerLean.NativeResearchJson
import ThinkerLean.JournalIO

open Lean Thinker.NativeResearch Thinker.NativeObservation Thinker.JournalIO

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["init", source, destination] =>
      let study ← parseFile (α := Study) source
      withJournalLock destination do
        if ← System.FilePath.pathExists destination then
          throw (IO.userError "Refusing to overwrite an existing journal")
        let j : Journal := ⟨study, []⟩
        save destination j
        emit j.report
    | ["step", path, proposalPath] =>
      let proposal ← parseFile (α := Proposal) proposalPath
      withJournalLock path do
        let j ← parseFile (α := Journal) path
        let next : Journal := { j with proposals := j.proposals ++ [proposal] }
        save path next
        emit next.report
    | ["show", path] => emit (← parseFile (α := Journal) path).report
    | ["plan", path] =>
      let j ← parseFile (α := Journal) path
      let s := j.replay
      emit (planJson s.context s.knowledge)
    | ["batch"] => batch Journal.report
    | _ =>
      (← IO.getStderr).putStrLn "Usage: thinker_research init STUDY.json JOURNAL.json | step JOURNAL.json PROPOSAL.json | show JOURNAL.json | plan JOURNAL.json | batch"
      return 2
    return 0
  catch error =>
    (← IO.getStderr).putStrLn error.toString
    return 1
