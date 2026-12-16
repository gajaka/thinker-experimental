import ThinkerLean.Composition
import ThinkerLean.Archive

namespace Thinker.Examples

def zeroQuestion : Question Nat := ⟨fun n => n = 0⟩
def oneQuestion : Question Nat := ⟨fun n => n = 1⟩
def impossibleQuestion : Question Nat := ⟨fun _ => False⟩

theorem mutual_transfer_does_not_mean_same_answers :
    MutualTransfer zeroQuestion oneQuestion ∧ ¬ SameAnswers zeroQuestion oneQuestion := by
  constructor
  · exact ⟨⟨⟨fun _ => 1, fun _ _ => rfl⟩⟩, ⟨⟨fun _ => 0, fun _ _ => rfl⟩⟩⟩
  · intro h
    have impossible : (0 : Nat) = 1 := (h 0).mp rfl
    contradiction

def broad : Question Unit := under (fun n : Nat => n ≤ 1) (fun n _ => n = 0)
def narrow : Question Unit := under (fun n : Nat => n = 0) (fun n _ => n = 0)

def narrowSolution : Solution narrow := ⟨(), fun _ h => h⟩

theorem restriction_cannot_in_general_be_reversed : ¬ Nonempty (Transfer narrow broad) := by
  rintro ⟨f⟩
  have invalid : (1 : Nat) = 0 := f.sound () narrowSolution.property 1 (by decide)
  contradiction

def squareQuestion (n : Nat) : Question Nat := ⟨fun answer => answer = n * n⟩

def squaresSolution : Solution (both (squareQuestion 2) (squareQuestion 3)) :=
  pairSolutions ⟨4, rfl⟩ ⟨9, rfl⟩

theorem concrete_nonbinary_answer :
    (both (squareQuestion 2) (squareQuestion 3)).accepts (4, 9) :=
  squaresSolution.property

theorem negative_alternative_does_not_close_parent :
    NoAnswer impossibleQuestion ∧ HasAnswer (either impossibleQuestion zeroQuestion) := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact ⟨.inr 0, rfl⟩

def approved : Review := ⟨true, true, true, true⟩

theorem review_flags_are_not_semantic_evidence :
    gate approved approved = true ∧ ¬ zeroQuestion.accepts 1 := by
  constructor
  · rfl
  · intro h
    contradiction

def solved : ResearchState Nat :=
  { artifact := ⟨0, "Which natural number equals zero?", "Supply the specified value",
                   "Exact natural numbers", zeroQuestion⟩
    work := .active
    interest := .high
    answer := some 0 }

theorem solved_sound : Sound solved := by
  intro a h
  exact (Option.some.inj h).symm

def retired := applyEdit (applyEdit solved (.setInterest .low)) (.setWork .retired)

theorem retirement_preserves_a_valid_answer :
    retired.answer = some 0 ∧ retired.artifact = solved.artifact ∧ Sound retired := by
  exact ⟨rfl, rfl, edit_preserves_sound
    (edit_preserves_sound solved_sound (.setInterest .low) trivial) (.setWork .retired) trivial⟩

theorem explicit_countercondition : BreaksSoundness solved (.recordAnswer 1) :=
  inadmissible_answer_breaks_soundness solved_sound 1 (by intro h; contradiction)

/-- Reinterpreting a stored answer under a new contract can invalidate it.
Such an edit is deliberately absent from the accepted Edit constructors. -/
def silentReinterpretation : ResearchState Nat :=
  { solved with artifact := { solved.artifact with contract := oneQuestion } }

theorem silent_reinterpretation_breaks_soundness : ¬ Sound silentReinterpretation := by
  intro h
  have invalid : (0 : Nat) = 1 := h 0 rfl
  contradiction

def demoChecks : List (String × Bool) :=
  [ ("all rejects an unresolved child", !completionAllowed .answered .all [.answered, .unanswered])
  , ("all accepts two completed obligations", completionAllowed .answered .all [.answered, .answeredNo])
  , ("any accepts one completed obligation", completionAllowed .answered .any [.unanswered, .answered])
  , ("any rejects zero completed obligations", !completionAllowed .answered .any [.unanswered, .partialAnswer])
  , ("custom leaves composition to its separate argument", completionAllowed .answered .custom [.unanswered])
  , ("a missing Rider assessment blocks admission", !gate approved ⟨true, true, true, false⟩)
  , ("nonbinary composition produces (4,9)", decide (squaresSolution.val = (4, 9)))
  , ("retirement retains the recorded answer", decide (retired.answer = some 0)) ]

end Thinker.Examples
