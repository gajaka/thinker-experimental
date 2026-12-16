import ThinkerLean.ExecutionJson
import ThinkerLean.JournalIO

open Lean Thinker.ExecutionCycle Thinker.JournalIO

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["init", source, destination] =>
      let spec ← parseFile (α := Spec) source
      withJournalLock destination do
        if ← System.FilePath.pathExists destination then
          throw (IO.userError "Refusing to overwrite an existing journal")
        let j : Journal := ⟨spec, []⟩
        save destination j
        emit j.report
    | ["step", path, proposalPath] =>
      let proposal ← parseFile (α := Proposal) proposalPath
      withJournalLock path do
        let j ← parseFile (α := Journal) path
        let old := j.replay
        let next : Journal := { j with proposals := j.proposals ++ [proposal] }
        let report := Json.mkObj [("state", toJson next.replay),
          ("decision", toJson (decideProposal old proposal)),
          ("failed_guards", toJson (failedGuards old proposal))]
        save path next
        emit report
    | ["show", path] =>
      let j ← parseFile (α := Journal) path
      emit j.report
    | ["batch"] => batch Journal.report
    | _ =>
      (← IO.getStderr).putStrLn "Usage: thinker_cycle init SPEC.json JOURNAL.json | step JOURNAL.json PROPOSAL.json | show JOURNAL.json | batch"
      return 2
    return 0
  catch error =>
    (← IO.getStderr).putStrLn error.toString
    return 1
