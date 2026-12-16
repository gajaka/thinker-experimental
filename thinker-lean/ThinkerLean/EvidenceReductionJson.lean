import ThinkerLean.EvidenceReduction
import ThinkerLean.ExecutionJson

/-! Tested IO boundary for the proved finite reducer. The parser and the
natural-language interpretation are not covered by the reduction theorems. -/
namespace Thinker.EvidenceReduction
open Lean
open Thinker.ExecutionCycle (exactFields field nonempty)

def verdictName : Verdict → String
  | .supported => "supported"
  | .contradicted => "contradicted"
  | .undetermined => "undetermined"

instance : ToJson Verdict := ⟨fun v => toJson (verdictName v)⟩
instance : FromJson Verdict := ⟨fun j => do
  match ← j.getStr? with
  | "supported" => return .supported
  | "contradicted" => return .contradicted
  | "undetermined" => return .undetermined
  | _ => throw "Unknown verdict"⟩

structure World where
  id : String
  verdict : Verdict

instance : FromJson World := ⟨fun j => do
  exactFields j ["id", "verdict"]
  return ⟨← field j "id", ← field j "verdict"⟩⟩

structure Passage where
  id : String
  cost : Nat
  allows : List String

instance : FromJson Passage := ⟨fun j => do
  exactFields j ["id", "cost", "allows"]
  return ⟨← field j "id", ← field j "cost", ← field j "allows"⟩⟩

structure Request where
  question : String
  answer : String
  sourceSha256 : String
  interpretationNote : String
  worlds : List World
  passages : List Passage
  selected : List String

instance : FromJson Request := ⟨fun j => do
  exactFields j ["schema", "question", "answer", "source_sha256", "interpretation_note",
    "worlds", "passages", "selected"]
  unless (← field (α := String) j "schema") == "thinker-evidence-reduction-v1" do
    throw "Unknown schema"
  let r : Request := ⟨← field j "question", ← field j "answer", ← field j "source_sha256",
    ← field j "interpretation_note", ← field j "worlds", ← field j "passages", ← field j "selected"⟩
  nonempty r.question "question"
  nonempty r.answer "answer"
  nonempty r.interpretationNote "interpretation note"
  unless r.sourceSha256.length == 64 &&
      r.sourceSha256.toList.all (fun c => "0123456789abcdef".contains c) do
    throw "Invalid declared source SHA256"
  if r.passages.length > 12 || r.worlds.length > 128 then
    throw "Exhaustive-search limit: at most 12 passages and 128 declared worlds"
  let ids := r.passages.map Passage.id
  let worlds := r.worlds.map World.id
  unless ids.eraseDups.length == ids.length && worlds.eraseDups.length == worlds.length do
    throw "Duplicate passage or world IDs"
  for id in ids ++ worlds do nonempty id "ID"
  unless r.selected.eraseDups.length == r.selected.length && r.selected.all ids.contains do
    throw "Selected IDs must be distinct original passage IDs"
  for p in r.passages do
    unless p.allows.eraseDups.length == p.allows.length && p.allows.all worlds.contains do
      throw "Allowed worlds must be distinct declared world IDs"
  return r⟩

def Request.model (r : Request) : Model String String where
  worlds := r.worlds.map World.id
  holds p w := ((r.passages.find? (fun row => row.id == p)).map
    (fun row => row.allows.contains w)).getD false
  verdict w := ((r.worlds.find? (fun row => row.id == w)).map World.verdict).getD .undetermined
  cost p := ((r.passages.find? (fun row => row.id == p)).map Passage.cost).getD 0

def Request.report (r : Request) : Json := Id.run do
  let m := r.model
  let d := r.passages.map Passage.id
  let result := minimize m d
  return Json.mkObj [
    ("schema", toJson "thinker-evidence-reduction-result-v1"),
    ("status", toJson (if consistent m d then "evaluated" else "inconsistent_model")),
    ("scope", toJson "Exact optimum in the supplied finite interpretation model; no source interpretation or semantic truth certification."),
    ("question", toJson r.question), ("answer", toJson r.answer),
    ("declared_source_sha256", toJson r.sourceSha256),
    ("interpretation_note", toJson r.interpretationNote),
    ("full_possible", toJson (verdicts.filter (possible m d))),
    ("selected_possible", toJson (verdicts.filter (possible m r.selected))),
    ("selected_preserves", toJson (check m d r.selected)),
    ("selected_cost", toJson (price m r.selected)),
    ("minimum", toJson result), ("minimum_cost", toJson (result.map (price m))),
    ("minimum_possible", toJson (result.map (fun s => verdicts.filter (possible m s)))),
    ("minimum_preserves", toJson (result.map (check m d))),
    ("subsets_considered", toJson (2 ^ d.length))]

def handle (input : String) : Json :=
  match do
    if input.length > 200000 then throw "Request exceeds 200000 characters"
    let j ← Json.parse input
    let r ← fromJson? (α := Request) j
    return r.report
  with
  | .ok report => report
  | .error e => Json.mkObj [("status", toJson "invalid_request"), ("reason", toJson e)]

end Thinker.EvidenceReduction
