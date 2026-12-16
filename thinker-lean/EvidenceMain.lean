import ThinkerLean.EvidenceReductionJson

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | [] => (← IO.getStdin).readToEnd
    | [file] => IO.FS.readFile file
    | _ => throw (IO.userError "Usage: thinker_evidence [request.json]")
  let report := Thinker.EvidenceReduction.handle input
  (← IO.getStdout).putStrLn report.compress
  return if (report.getObjValAs? String "status").toOption == some "invalid_request" then 2 else 0
