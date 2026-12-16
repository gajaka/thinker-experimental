import Lean
import ThinkerLean.ExecutionCycle

/-! Strict field decoding and serialization for the native pilot. This module
is exercised by integration tests; its parser is not formally verified. -/
namespace Thinker.ExecutionCycle
open Lean

def relationName : Relation → String
  | .sameInformation => "same_information"
  | .leftStrictlyRefines => "left_strictly_refines_right"
  | .rightStrictlyRefines => "right_strictly_refines_left"
  | .incomparable => "incomparable"

instance : ToJson Relation := ⟨fun r => toJson (relationName r)⟩
instance : FromJson Relation := ⟨fun j => do
  match ← j.getStr? with
  | "same_information" => return .sameInformation
  | "left_strictly_refines_right" => return .leftStrictlyRefines
  | "right_strictly_refines_left" => return .rightStrictlyRefines
  | "incomparable" => return .incomparable
  | _ => throw "Unknown information relation"⟩

def exactFields (j : Json) (expected : List String) : Except String Unit := do
  let actual := (← j.getObj?).toList.map Prod.fst
  unless actual.length == expected.length && expected.all actual.contains do
    throw s!"Expected exactly these fields: {expected}"

def field {α : Type} [FromJson α] (j : Json) (key : String) : Except String α := do
  fromJson? (← j.getObjVal? key)

def nonempty (s : String) (label : String) : Except String Unit := do
  if s.trimAscii.toString.isEmpty then throw s!"Empty {label}"

instance : ToJson Row := ⟨fun r => Json.mkObj
  [("world", toJson r.world), ("left", toJson r.left), ("right", toJson r.right)]⟩
instance : FromJson Row := ⟨fun j => do
  exactFields j ["world", "left", "right"]
  let r : Row := ⟨← field j "world", ← field j "left", ← field j "right"⟩
  nonempty r.world "world ID"
  for label in r.left ++ r.right do nonempty label "answer label"
  return r⟩

instance : ToJson Spec := ⟨fun s => Json.mkObj
  [("id", toJson s.id), ("meaning", toJson s.meaning), ("purpose", toJson s.purpose),
   ("context", toJson s.context), ("assumptions", toJson s.assumptions), ("rows", toJson s.rows)]⟩
instance : FromJson Spec := ⟨fun j => do
  exactFields j ["id", "meaning", "purpose", "context", "assumptions", "rows"]
  let s : Spec := ⟨← field j "id", ← field j "meaning", ← field j "purpose",
    ← field j "context", ← field j "assumptions", ← field j "rows"⟩
  for value in [s.id, s.meaning, s.purpose, s.context] do nonempty value "question field"
  for assumption in s.assumptions do nonempty assumption "assumption"
  unless (s.rows.map Row.world).eraseDups.length == s.rows.length do
    throw "Duplicate world IDs"
  unless s.assumptions.eraseDups.length == s.assumptions.length do
    throw "Duplicate assumptions"
  match s.rows with
  | [] => pure () -- The handler explicitly refuses an empty context.
  | first :: _ =>
    unless s.rows.all (fun r => r.left.length == first.left.length &&
        r.right.length == first.right.length) do
      throw "Inconsistent answer-map arity"
  return s⟩

instance : ToJson Assessment := ⟨fun a => Json.mkObj
  [("decision", toJson a.decision), ("note", toJson a.note)]⟩
instance : FromJson Assessment := ⟨fun j => do
  exactFields j ["decision", "note"]
  return ⟨← field j "decision", ← field j "note"⟩⟩

instance : ToJson Riders := ⟨fun r => Json.mkObj
  [("question", toJson r.question), ("assumptions", toJson r.assumptions),
   ("insight", toJson r.insight), ("justification", toJson r.justification)]⟩
instance : FromJson Riders := ⟨fun j => do
  exactFields j ["question", "assumptions", "insight", "justification"]
  return ⟨← field j "question", ← field j "assumptions", ← field j "insight",
    ← field j "justification"⟩⟩

instance : ToJson Proposal := ⟨fun p => Json.mkObj
  [("base_revision", toJson p.baseRevision), ("target", toJson p.target),
   ("context", toJson p.context), ("assumptions", toJson p.assumptions),
   ("skill", toJson p.skill), ("operation", toJson p.operation), ("reason", toJson p.reason),
   ("before", toJson p.before), ("after", toJson p.after), ("claimed", toJson p.claimed)]⟩
instance : FromJson Proposal := ⟨fun j => do
  exactFields j ["base_revision", "target", "context", "assumptions", "skill",
    "operation", "reason", "before", "after", "claimed"]
  return ⟨← field j "base_revision", ← field j "target", ← field j "context",
    ← field j "assumptions", ← field j "skill", ← field j "operation",
    ← field j "reason", ← field j "before", ← field j "after", ← field j "claimed"⟩⟩

def rejectionName : Rejection → String
  | .guards => "precondition_failed"
  | .emptyDomain => "empty_domain"
  | .incorrectClaim => "incorrect_claim"

instance : ToJson Decision := ⟨fun d => match d with
  | .accepted r => Json.mkObj [("status", toJson "accepted"), ("relation", toJson r)]
  | .rejected reason => Json.mkObj
      [("status", toJson "rejected"), ("reason", toJson (rejectionName reason))]⟩

instance : ToJson Entry := ⟨fun e => Json.mkObj
  [("proposal", toJson e.proposal), ("decision", toJson e.decision)]⟩

instance : ToJson State := ⟨fun s => Json.mkObj
  [("spec", toJson s.spec), ("revision", toJson s.revision), ("answer", toJson s.answer),
   ("attempts", toJson s.history.length), ("history", toJson s.history)]⟩

/-- The journal retains requests. Answers and statuses are recomputed on replay. -/
structure Journal where
  spec : Spec
  proposals : List Proposal

instance : ToJson Journal := ⟨fun j => Json.mkObj
  [("schema", toJson "thinker-lean-cycle-v1"), ("spec", toJson j.spec),
   ("proposals", toJson j.proposals)]⟩
instance : FromJson Journal := ⟨fun j => do
  exactFields j ["schema", "spec", "proposals"]
  unless (← field (α := String) j "schema") == "thinker-lean-cycle-v1" do
    throw "Unsupported native journal schema"
  return ⟨← field j "spec", ← field j "proposals"⟩⟩

def Journal.replay (j : Journal) : State := run (initial j.spec) j.proposals

def Journal.report (j : Journal) : Json := Json.mkObj
  [("schema", toJson "thinker-lean-cycle-report-v1"),
   ("scope", toJson "Finite answer maps; native execution of a proved transition function. IO and model interpretation are not proved."),
   ("state", toJson j.replay)]

end Thinker.ExecutionCycle
