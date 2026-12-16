import ThinkerLean.GoalPolicy

def parseInput (line : String) : Except String (Nat × Nat × Nat × Nat) := do
  let fields := (line.trimAscii.toString.splitOn " ").filter (· != "")
  let values ← fields.mapM fun s => match s.toNat? with
    | some n => Except.ok n
    | none => Except.error "Expected natural numbers"
  match values with
  | [g, s, a, v] =>
    if g < 3 && s < 16384 && a < 128 && v < 128 then pure (g,s,a,v)
    else throw "Input outside the declared finite policy encoding"
  | _ => throw "Expected: goal state attempted available"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match parseInput line with
    | .error message =>
      throw (IO.userError message)
    | .ok (g,s,a,v) =>
      output.putStrLn (toString (Thinker.GoalPolicy.oracle g s a v))
