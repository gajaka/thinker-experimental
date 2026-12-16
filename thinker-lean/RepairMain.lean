import ThinkerLean.InterfaceRepairJson

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | [] => (← IO.getStdin).readToEnd
    | [file] => IO.FS.readFile file
    | _ => throw (IO.userError "Usage: thinker_repair [request.json]")
  let report := Thinker.InterfaceRepair.handle input
  (← IO.getStdout).putStrLn report.compress
  return if (report.getObjValAs? String "status").toOption == some "invalid_request" then 2 else 0
