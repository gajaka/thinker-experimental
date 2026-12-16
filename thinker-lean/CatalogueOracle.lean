import Lean
import ThinkerLean.CataloguePolicy

open Lean Thinker Thinker.MethodContract

structure WireLiteral where
  fact : String
  positive : Bool
  deriving FromJson

structure WireFact where
  id : String
  meaning : String
  control : Bool
  positive : List String
  negative : List String
  deriving FromJson

def WireFact.value (f : WireFact) : Fact String :=
  ⟨f.id, f.meaning, f.control, f.positive, f.negative⟩

structure WireState where
  scope : String
  facts : List WireFact
  deriving FromJson

def WireState.value (s : WireState) : Snapshot String := ⟨s.scope, s.facts.map WireFact.value⟩

structure WireMethod where
  id : String
  requires : List WireLiteral
  writes : List String
  contributes : List String
  kind : String
  cost : Nat
  outcomes : List String
  deriving FromJson

def outcomeOf (s : String) : Except String Outcome :=
  match s with
  | "progress" => pure .progress | "negative_result" => pure .negative
  | "inconclusive" => pure .inconclusive | "tool_failure" => pure .failure
  | _ => throw "Unknown outcome"

def WireMethod.value (m : WireMethod) : Except String (Method String) := do
  let kind ← match m.kind with
    | "derive" => pure Kind.derive | "expand" => pure Kind.expand | "check" => pure Kind.check
    | _ => throw "Unknown method kind"
  let outcomes ← m.outcomes.mapM outcomeOf
  pure ⟨m.id, m.requires.map (fun l => ⟨l.fact, l.positive⟩),
        m.writes, m.contributes, kind, m.cost, outcomes⟩

structure Request where
  mode : String
  before : WireState
  after : WireState
  methods : List WireMethod
  selected : String
  outcome : String
  routes : List (List WireLiteral)
  attempted : List String
  available : List String
  criteriaMatches : Bool
  rejected : Bool
  deriving FromJson

def distinct (xs : List String) : Bool := decide xs.Nodup

def respond (r : Request) : Except String Json := do
  unless distinct (r.before.facts.map (·.id)) && distinct (r.after.facts.map (·.id)) &&
      distinct (r.methods.map (·.id)) do throw "Duplicate fact or method identity"
  let methods ← r.methods.mapM WireMethod.value
  let ids := r.before.facts.map (·.id)
  let names := r.methods.map (·.id)
  unless methods.all (fun m => (m.writes ++ m.contributes).all ids.contains &&
      m.requires.all (fun l => ids.contains l.fact)) do throw "Unbound method fact"
  unless (r.attempted ++ r.available).all names.contains do throw "Unbound method availability"
  if r.mode == "effects" then
    let some m := methods.find? (·.id == r.selected) | throw "Unknown selected method"
    let outcome ← outcomeOf r.outcome
    return Json.mkObj [("accepted", toJson (checkResult m r.before.value r.after.value outcome))]
  else if r.mode == "choose" then
    unless !r.routes.isEmpty && r.routes.all (fun xs => !xs.isEmpty && xs.all (fun l => ids.contains l.fact)) do
      throw "Invalid goal route"
    let routes := r.routes.map fun xs => xs.map fun l => ResearchKernel.Literal.mk l.fact l.positive
    let d := CataloguePolicy.decideNext r.before.value routes methods
      r.attempted.contains r.available.contains r.criteriaMatches r.rejected
    return match d with
      | .step id => Json.mkObj [("status",toJson "step"),("selected",toJson id)]
      | .complete => Json.mkObj [("status",toJson "complete")]
      | .unresolved => Json.mkObj [("status",toJson "partial")]
      | .blocked => Json.mkObj [("status",toJson "blocked")]
  else throw "Unknown oracle mode"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let json ← Json.parse line
      let request ← fromJson? json
      respond request
    match result with
    | .ok value => output.putStrLn value.compress
    | .error message => throw (IO.userError message)
