import Lean
import ThinkerProbability
import Examples
import ObservationSemantics

open Lean Elab Command

/-- Inspect all theorem declarations in the project namespace, including generated ones. -/
elab "#audit_probability" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut entries : Array Json := #[]
  for (name, info) in env.constants.toList.toArray.qsort (fun x y => Name.lt x.1 y.1) do
    if name.toString.startsWith "ThinkerProbability." then
      match info with
      | .axiomInfo _ => throwError "Project axiom is not permitted: {name}"
      | .thmInfo _ =>
        let axioms ← collectAxioms name
        for axiomName in axioms do
          unless allowed.contains axiomName do
            throwError "Unexpected axiom in {name}: {axiomName}"
        entries := entries.push (Json.mkObj [
          ("name", toJson name.toString), ("axioms", toJson (axioms.map Name.toString))])
      | _ => pure ()
  if entries.isEmpty then throwError "No project theorems found"
  let report := Json.mkObj [
    ("status", toJson ("PASS" : String)),
    ("theorem_declarations", toJson entries.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("entries", Json.arr entries)]
  liftIO (IO.println ("THINKER_PROBABILITY_AUDIT " ++ report.compress))

#audit_probability
