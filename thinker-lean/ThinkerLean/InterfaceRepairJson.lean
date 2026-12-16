import ThinkerLean.InterfaceRepair
import ThinkerLean.ExecutionJson

namespace Thinker.InterfaceRepair
open Lean
open Thinker.ExecutionCycle (exactFields field nonempty)

instance : FromJson Row := ⟨fun j => do
  exactFields j ["id", "features", "target"]
  return ⟨← field j "id", ← field j "features", ← field j "target"⟩⟩

structure Request where
  binding : String
  mode : String
  width : Nat
  rows : List Row
  columns : List Nat
  witnesses : List (String × String)
  bound : Nat

instance : FromJson Request := ⟨fun j => do
  exactFields j ["schema", "binding", "mode", "width", "rows", "columns", "witnesses", "bound"]
  unless (← field (α := String) j "schema") == "thinker-interface-repair-v1" do
    throw "Unknown schema"
  let r : Request := ⟨← field j "binding", ← field j "mode", ← field j "width",
    ← field j "rows", ← field j "columns", ← field j "witnesses", ← field j "bound"⟩
  nonempty r.binding "binding"
  unless ["check", "propose", "bound"].contains r.mode do throw "Unknown mode"
  unless 0 < r.width && r.width ≤ 8 && 0 < r.rows.length && r.rows.length ≤ 512 do
    throw "Expected 1..8 features and 1..512 rows"
  let ids := r.rows.map Row.id
  unless ids.eraseDups.length == ids.length do throw "Duplicate row IDs"
  for row in r.rows do
    nonempty row.id "row ID"
    unless row.features.length == r.width do throw "Wrong row width"
  unless r.columns.eraseDups == r.columns && r.columns.all (fun i => i < r.width) do
    throw "Duplicate or out-of-range columns"
  unless r.witnesses.length ≤ 512 do throw "Too many witnesses"
  for (a, b) in r.witnesses do
    unless ids.contains a && ids.contains b && a != b do throw "Unknown or identical witness rows"
  return r⟩

def Request.pairs (r : Request) : List (Row × Row) :=
  r.witnesses.filterMap fun (a, b) => do
    let x ← r.rows.find? (fun row => row.id == a)
    let y ← r.rows.find? (fun row => row.id == b)
    return (x, y)

def Request.report (r : Request) : Json := Id.run do
  let common := [("schema", toJson "thinker-interface-repair-result-v1"),
    ("binding", toJson r.binding), ("mode", toJson r.mode), ("columns", toJson r.columns)]
  if r.mode == "bound" then
    return Json.mkObj (common ++ [("within_bound", toJson (r.rows.all (fun row => row.target ≤ r.bound)))])
  if r.mode == "propose" then
    let candidates := extensions r.rows r.width r.pairs r.columns
    let screened := ((List.range r.width).filter (fun i => !r.columns.contains i)).map fun i =>
      let c := r.columns ++ [i]
      Json.mkObj [("columns", toJson c), ("blocked_by_witness", toJson (blocked r.rows r.pairs c))]
    return Json.mkObj (common ++ [("candidates", toJson candidates),
      ("screened", toJson screened), ("status", toJson "unproved_proposals")])
  let passed := sufficient r.rows r.columns
  let witness := (findWitness r.rows r.columns).map (fun (a,b) => (a.id, b.id))
  return Json.mkObj (common ++ [("status", toJson (if passed then "established" else "refuted")),
    ("sufficient", toJson passed), ("witness", toJson witness),
    ("witness_valid", toJson ((findWitness r.rows r.columns).map
      (fun (a,b) => witnessValid r.rows r.columns a b)))])

def handle (input : String) : Json :=
  match do
    if input.length > 500000 then throw "Request too large"
    let r ← fromJson? (α := Request) (← Json.parse input)
    return r.report
  with
  | .ok report => report
  | .error e => Json.mkObj [("status", toJson "invalid_request"), ("reason", toJson e)]

end Thinker.InterfaceRepair
