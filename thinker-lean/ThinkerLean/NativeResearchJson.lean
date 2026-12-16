import ThinkerLean.NativeResearch
import ThinkerLean.ExecutionJson

/-! Strict native protocol. Serialization and interpretation are tested, not
included in the pure transition proof. Journals store inputs, never trusted outputs. -/
namespace Thinker.NativeResearch
open Lean NativeObservation
open ExecutionCycle (exactFields field nonempty)

instance : ToJson Study := ⟨fun s => Json.mkObj
  [("question", toJson s.question), ("probes", toJson s.probes),
   ("available", toJson s.available)]⟩
instance : FromJson Study := ⟨fun j => do
  exactFields j ["question", "probes", "available"]
  let s : Study := ⟨← field j "question", ← field j "probes", ← field j "available"⟩
  if s.question.rows.isEmpty then throw "Empty model domain"
  for probe in s.probes do nonempty probe "probe ID"
  unless s.probes.eraseDups.length == s.probes.length do throw "Duplicate probe IDs"
  unless s.available.eraseDups.length == s.available.length do throw "Duplicate availability"
  unless s.available.all (fun i => i < s.probes.length) do throw "Invalid available probe"
  unless s.question.rows.all (fun row => row.left.length == s.probes.length) do
    throw "Probe map arity does not match the catalogue"
  return s⟩

instance : ToJson Observation := ⟨fun o => Json.mkObj
  [("id", toJson o.id), ("probe", toJson o.probe), ("value", toJson o.value),
   ("source", toJson o.source)]⟩
instance : FromJson Observation := ⟨fun j => do
  exactFields j ["id", "probe", "value", "source"]
  return ⟨← field j "id", ← field j "probe", ← field j "value", ← field j "source"⟩⟩

instance : ToJson Action := ⟨fun a => match a with
  | .compare c => Json.mkObj [("kind", toJson "compare"), ("claimed", toJson c)]
  | .record o => Json.mkObj [("kind", toJson "record"), ("observation", toJson o)]
  | .establish c => Json.mkObj [("kind", toJson "establish"), ("claimed", toJson c)]⟩
instance : FromJson Action := ⟨fun j => do
  match ← field (α := String) j "kind" with
  | "compare" =>
    exactFields j ["kind", "claimed"]
    return .compare (← field j "claimed")
  | "record" =>
    exactFields j ["kind", "observation"]
    return .record (← field j "observation")
  | "establish" =>
    exactFields j ["kind", "claimed"]
    return .establish (← field j "claimed")
  | _ => throw "Unsupported typed action"⟩

instance : ToJson Proposal := ⟨fun p => Json.mkObj
  [("base_revision", toJson p.baseRevision), ("target", toJson p.target),
   ("context", toJson p.context), ("assumptions", toJson p.assumptions),
   ("skill", toJson p.skill), ("operation", toJson p.operation), ("reason", toJson p.reason),
   ("before", toJson p.before), ("after", toJson p.after), ("action", toJson p.action)]⟩
instance : FromJson Proposal := ⟨fun j => do
  exactFields j ["base_revision", "target", "context", "assumptions", "skill",
    "operation", "reason", "before", "after", "action"]
  return ⟨← field j "base_revision", ← field j "target", ← field j "context",
    ← field j "assumptions", ← field j "skill", ← field j "operation", ← field j "reason",
    ← field j "before", ← field j "after", ← field j "action"⟩⟩

instance : ToJson Knowledge := ⟨fun k => Json.mkObj
  [("observations", toJson k.observations), ("analysis", toJson k.analysis),
   ("answer", toJson k.answer)]⟩
instance : ToJson Reply := ⟨fun r => match r with
  | .compared relation => Json.mkObj [("kind", toJson "compared"), ("relation", toJson relation)]
  | .recorded o => Json.mkObj [("kind", toJson "recorded"), ("observation", toJson o)]
  | .established a => Json.mkObj [("kind", toJson "established"), ("answer", toJson a)]⟩

def decisionJson : Except String (Knowledge × Reply) → Json
  | .ok (k, r) => Json.mkObj [("status", toJson "accepted"),
      ("knowledge", toJson k), ("reply", toJson r)]
  | .error e => Json.mkObj [("status", toJson "rejected"), ("reason", toJson e)]

def planJson (study : Study) (k : Knowledge) : Json :=
  match plan study k with
  | .done => Json.mkObj [("kind", toJson "done")]
  | .establish => Json.mkObj [("kind", toJson "establish"),
      ("candidate_answer", toJson (commonAnswer (active study k)))]
  | .unresolved => Json.mkObj [("kind", toJson "unresolved"),
      ("reason", toJson "No unobserved available probe separates remaining worlds; no claim of scientific impossibility.")]
  | .requestProbe i => Json.mkObj [("kind", toJson "request_probe"), ("probe", toJson i),
      ("probe_id", toJson study.probes[i]?),
      ("possible_values", toJson (((active study k).filterMap fun r => r.left[i]?).eraseDups)),
      ("reason", toJson "First available unobserved probe separating remaining worlds; not an optimal value or cost policy.")]

def stateJson (s : State) : Json := Json.mkObj
  [("study", toJson s.context), ("revision", toJson s.revision),
   ("attempts", toJson s.history.length), ("knowledge", toJson s.knowledge),
   ("active_worlds", toJson ((active s.context s.knowledge).map ExecutionCycle.Row.world)),
   ("possible_answers", toJson (((active s.context s.knowledge).map ExecutionCycle.Row.right).eraseDups)),
   ("plan", planJson s.context s.knowledge),
   ("history", toJson (s.history.map fun e => Json.mkObj
     [("before", toJson e.before),
      ("active_worlds_before", toJson ((active s.context e.before).map ExecutionCycle.Row.world)),
      ("proposal", toJson e.proposal), ("decision", decisionJson e.result)]))]

structure Journal where
  study : Study
  proposals : List Proposal

instance : ToJson Journal := ⟨fun j => Json.mkObj
  [("schema", toJson "thinker-native-research-v1"), ("study", toJson j.study),
   ("proposals", toJson j.proposals)]⟩
instance : FromJson Journal := ⟨fun j => do
  exactFields j ["schema", "study", "proposals"]
  unless (← field (α := String) j "schema") == "thinker-native-research-v1" do
    throw "Unsupported native research journal schema"
  return ⟨← field j "study", ← field j "proposals"⟩⟩

def Journal.replay (j : Journal) : State := run (initial j.study) j.proposals
def Journal.report (j : Journal) : Json := Json.mkObj
  [("schema", toJson "thinker-native-research-report-v1"),
   ("scope", toJson "Exact finite model with externally reported observations. Conditional answers require model coverage and truthful readings. Native planner uses catalogue order, not optimal interestingness."),
   ("state", stateJson j.replay)]

end Thinker.NativeResearch
