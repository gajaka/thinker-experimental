import Lean

/-! Shared native journal IO. Tested operational boundary; not a formal model
of the filesystem, compiler, concurrent adversaries or crash durability. -/
namespace Thinker.JournalIO
open Lean

def parseFile {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok result => return result
  | .error message => throw (IO.userError s!"{path}: {message}")

/-- A cooperative lock. A crash can leave its directory for inspection. -/
def withJournalLock {α : Type} (path : System.FilePath) (action : IO α) : IO α := do
  let lock := System.FilePath.mk (path.toString ++ ".lock")
  IO.FS.createDir lock
  try action finally IO.FS.removeDir lock

def save {α : Type} [ToJson α] (path : System.FilePath) (value : α) : IO Unit := do
  let tmp := System.FilePath.mk (path.toString ++ ".tmp")
  try
    IO.FS.writeFile tmp ((toJson value).pretty ++ "\n")
    IO.FS.rename tmp path
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

def emit (value : Json) : IO Unit := do
  (← IO.getStdout).putStrLn value.compress

def batch {α : Type} [FromJson α] (report : α → Json) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := α)) with
    | .ok j => emit (report j)
    | .error message => emit (Json.mkObj [("error", toJson message)])

end Thinker.JournalIO
