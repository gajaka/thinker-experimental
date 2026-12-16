import ThinkerLean.EvidenceReduction

namespace Thinker.EvidenceReduction.Examples

def joint : Model Nat (Bool × Bool) where
  worlds := [(false, false), (false, true), (true, false), (true, true)]
  holds p w := match p with
    | 0 => w.1
    | 1 => w.2
    | 2 => w.1 && w.2
    | _ => true
  verdict w := if w.1 && w.2 then .supported else .contradicted
  cost p := if p = 2 then 5 else 1

/-- Neither member of the pair suffices; the pair does. -/
theorem joint_evidence_required :
    check joint [0, 1] [] = false ∧
    check joint [0, 1] [0] = false ∧
    check joint [0, 1] [1] = false ∧
    check joint [0, 1] [0, 1] = true := by decide

theorem joint_witness :
    Compatible joint [0] (true, false) ∧
    joint.verdict (true, false) = .contradicted := by simp [Compatible, joint]

/-- Both worlds must be covered jointly; certification gain need not have
diminishing returns. This is a counterexample, not a universal failure of greedy. -/
def benefit (s : List Nat) : Nat := if check joint [0, 1] s then 1 else 0

theorem not_diminishing_returns :
    benefit [1] - benefit [] < benefit [0, 1] - benefit [0] := by decide

/-- A two-passage explanation can be cheaper than a sufficient single passage. -/
theorem exact_cost_example : minimize joint [0, 1, 2] = some [0, 1] := by decide

theorem exact_cost_globally_minimal :
    ∀ s, s.Sublist [0, 1, 2] → Preserves joint [0, 1, 2] s →
      price joint [0, 1] ≤ price joint s :=
  (minimize_sound_optimal joint [0, 1, 2] [0, 1] exact_cost_example).2.2

def conflict : Model Nat Bool where
  worlds := [false, true]
  holds p w := if p = 0 then w else !w
  verdict w := if w then .supported else .contradicted
  cost _ := 1

theorem contradiction_is_not_a_certificate :
    check conflict [0, 1] [0, 1] = false ∧ minimize conflict [0, 1] = none := by decide

def ambiguity : Model Nat Bool where
  worlds := [false, true]
  holds _ _ := true
  verdict w := if w then .supported else .contradicted
  cost _ := 1

/-- Empty evidence may preserve ambiguity; it is not a supported answer. -/
theorem ambiguity_is_preserved :
    minimize ambiguity [0] = some [] ∧
    possible ambiguity [] .supported = true ∧
    possible ambiguity [] .contradicted = true := by decide

def checks : List (String × Bool) :=
  [("evidence: both passages needed", check joint [0, 1] [0, 1] &&
      !(check joint [0, 1] [0]) && !(check joint [0, 1] [1])),
   ("evidence: exact cost minimum", minimize joint [0, 1, 2] == some [0, 1]),
   ("evidence: inconsistent source refused", minimize conflict [0, 1] == none),
   ("evidence: ambiguity preserved without invented certainty", minimize ambiguity [0] == some [] &&
      possible ambiguity [] .supported && possible ambiguity [] .contradicted),
   ("evidence: unknown passage cannot be certified", !(check joint [0, 1] [99]))]

end Thinker.EvidenceReduction.Examples
