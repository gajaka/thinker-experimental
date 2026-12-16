import ThinkerLean.Information
import Std

/-! Exact, finite interface obligations. The functions below are executed by
the native checker. A passing proposal screen is deliberately not a proof of
sufficiency. Source interpretation and the Python coordinator are outside scope. -/
namespace Thinker.InterfaceRepair

structure Row where
  id : String
  features : List Nat
  target : Nat
  deriving Repr, DecidableEq

def project (columns : List Nat) (r : Row) : List Nat :=
  columns.map (fun i => r.features[i]?.getD 0)

def obstructs (columns : List Nat) (a b : Row) : Bool :=
  project columns a == project columns b && !(a.target == b.target)

def sufficient (rows : List Row) (columns : List Nat) : Bool :=
  rows.all fun a => rows.all fun b => decide
    (project columns a = project columns b → a.target = b.target)

def Sufficient (rows : List Row) (columns : List Nat) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, project columns a = project columns b → a.target = b.target

theorem obstructs_correct (columns : List Nat) (a b : Row) :
    obstructs columns a b = true ↔
      project columns a = project columns b ∧ a.target ≠ b.target := by
  simp [obstructs, Bool.and_eq_true, beq_iff_eq]

theorem sufficient_correct (rows : List Row) (columns : List Nat) :
    sufficient rows columns = true ↔ Sufficient rows columns := by
  simp only [sufficient, Sufficient, List.all_eq_true, decide_eq_true_eq]

def witnessValid (rows : List Row) (columns : List Nat) (a b : Row) : Bool :=
  decide (a ∈ rows) && decide (b ∈ rows) && obstructs columns a b

theorem witness_refutes (rows : List Row) (columns : List Nat) (a b : Row)
    (h : witnessValid rows columns a b = true) : ¬ Sufficient rows columns := by
  have parts : a ∈ rows ∧ b ∈ rows ∧
      project columns a = project columns b ∧ a.target ≠ b.target := by
    simpa [witnessValid, obstructs, Bool.and_eq_true, and_assoc, beq_iff_eq] using h
  intro yes
  exact parts.2.2.2 (yes a parts.1 b parts.2.1 parts.2.2.1)

theorem no_decoder (rows : List Row) (columns : List Nat) (a b : Row)
    (h : witnessValid rows columns a b = true) :
    ¬ ∃ decode : List Nat → Nat, ∀ r ∈ rows, decode (project columns r) = r.target := by
  intro ⟨decode, correct⟩
  apply witness_refutes rows columns a b h
  intro x hx y hy eq
  rw [← correct x hx, ← correct y hy, eq]

def blocked (rows : List Row) (witnesses : List (Row × Row)) (columns : List Nat) : Bool :=
  witnesses.any fun w => witnessValid rows columns w.1 w.2

theorem blocked_refutes (rows : List Row) (witnesses : List (Row × Row))
    (columns : List Nat) (h : blocked rows witnesses columns = true) :
    ¬ Sufficient rows columns := by
  obtain ⟨w, _, valid⟩ := List.any_eq_true.mp h
  exact witness_refutes rows columns w.1 w.2 valid

/-- Proposal generation only: extend the interface and exclude known witnesses.
The caller must separately check the remaining candidates over the whole domain. -/
def extensions (rows : List Row) (width : Nat) (witnesses : List (Row × Row))
    (columns : List Nat) : List (List Nat) :=
  ((List.range width).filter (fun i => !columns.contains i)).map
    (fun i => columns ++ [i]) |>.filter (fun candidate => !blocked rows witnesses candidate)

theorem extension_keeps_columns (rows : List Row) (width : Nat)
    (witnesses : List (Row × Row)) (columns candidate : List Nat)
    (h : candidate ∈ extensions rows width witnesses columns) :
    ∃ i, candidate = columns ++ [i] := by
  obtain ⟨i, _, eq⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨i, eq.symm⟩

def findWitness (rows : List Row) (columns : List Nat) : Option (Row × Row) :=
  rows.findSome? fun a => (rows.find? (fun b => obstructs columns a b)).map (fun b => (a, b))

/-- All components of one route are needed; independent routes are alternatives. -/
def usable (rejected : List String) (route : List String) : Bool :=
  !route.isEmpty && route.all (fun premise => !rejected.contains premise)

theorem reject_needed_route (rejected route : List String) (helper : String)
    (needed : helper ∈ route) : usable (helper :: rejected) route = false := by
  simp only [usable, Bool.and_eq_false_iff, Bool.not_eq_false', List.all_eq_false]
  right
  exact ⟨helper, needed, by simp⟩

theorem preserve_independent_route (rejected route : List String) (helper : String)
    (independent : helper ∉ route) :
    usable (helper :: rejected) route = usable rejected route := by
  have same : ∀ rs : List String, helper ∉ rs →
      (rs.all fun x => !(helper :: rejected).contains x) =
      (rs.all fun x => !rejected.contains x) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hn
      have ne : x ≠ helper := by intro h; subst x; exact hn (by simp)
      have rest : helper ∉ xs := fun h => hn (by simp [h])
      simp only [List.all_cons]
      rw [ih rest]
      simp [ne]
  simp only [usable, same route independent]

/-- The concrete processor example: exact unsigned addition, no machine-code
or compiler claim. The modulo/division interface applies to every natural sum. -/
theorem byte_recombine (a b : Nat) :
    (a + b) % 256 + 256 * ((a + b) / 256) = a + b := by
  exact Nat.mod_add_div (a + b) 256

theorem byte_sum_bound (a b : Nat) (ha : a < 256) (hb : b < 256) :
    a + b < 511 := by omega

theorem byte_carry_bit (a b : Nat) (ha : a < 256) (hb : b < 256) :
    (a + b) / 256 ≤ 1 := by omega

theorem byte_sum_reachable (s : Nat) (hs : s < 511) :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ a + b = s := by
  by_cases small : s < 256
  · exact ⟨s, 0, small, by omega, by omega⟩
  · exact ⟨255, s - 255, by omega, by omega, by omega⟩

theorem low_byte_insufficient :
    ¬ ∃ decode : Nat → Nat, ∀ a b : Nat, a < 256 → b < 256 →
      decode ((a + b) % 256) = a + b := by
  rintro ⟨decode, h⟩
  have zero := h 0 0 (by omega) (by omega)
  have overflow := h 255 1 (by omega) (by omega)
  simp at zero overflow
  omega

end Thinker.InterfaceRepair
