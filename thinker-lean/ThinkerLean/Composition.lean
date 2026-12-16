import ThinkerLean.Transfer

namespace Thinker

universe u v w
variable {A : Type u} {B : Type v}

def both (q : Question A) (r : Question B) : Question (A × B) :=
  ⟨fun answer => q.accepts answer.1 ∧ r.accepts answer.2⟩

def either (q : Question A) (r : Question B) : Question (Sum A B) :=
  ⟨fun answer => match answer with
    | .inl a => q.accepts a
    | .inr b => r.accepts b⟩

def pairSolutions {q : Question A} {r : Question B}
    (a : Solution q) (b : Solution r) : Solution (both q r) :=
  ⟨(a.val, b.val), a.property, b.property⟩

theorem both_answerable_iff (q : Question A) (r : Question B) :
    HasAnswer (both q r) ↔ HasAnswer q ∧ HasAnswer r := by
  constructor
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), ha, hb⟩

theorem either_answerable_iff (q : Question A) (r : Question B) :
    HasAnswer (either q r) ↔ HasAnswer q ∨ HasAnswer r := by
  constructor
  · rintro ⟨a | b, h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨.inl a, ha⟩
    · exact ⟨.inr b, hb⟩

theorem negative_child_blocks_both {q : Question A} {r : Question B}
    (hq : NoAnswer q) : NoAnswer (both q r) := by
  intro h
  exact hq ((both_answerable_iff q r).mp h).1

theorem negative_children_block_either {q : Question A} {r : Question B}
    (hq : NoAnswer q) (hr : NoAnswer r) : NoAnswer (either q r) := by
  intro h
  exact ((either_answerable_iff q r).mp h).elim hq hr

theorem positive_alternative_suffices {q : Question A} {r : Question B}
    (hr : HasAnswer r) : HasAnswer (either q r) :=
  (either_answerable_iff q r).mpr (Or.inr hr)

/-- Indexed children can be shared by several parents; no copies are required.
The rule carries the substantive proof, not merely child completion flags. -/
structure CompositionRule {I : Type w} {Answers : I → Type u}
    (children : (i : I) → Question (Answers i)) (parent : Question B) where
  assemble : ((i : I) → Answers i) → B
  sound : ∀ answers, (∀ i, (children i).accepts (answers i)) →
    parent.accepts (assemble answers)

def CompositionRule.close {I : Type w} {Answers : I → Type u}
    {children : (i : I) → Question (Answers i)} {parent : Question B}
    (rule : CompositionRule children parent)
    (solutions : (i : I) → Solution (children i)) : Solution parent :=
  ⟨rule.assemble (fun i => (solutions i).val),
   rule.sound _ (fun i => (solutions i).property)⟩

theorem composition_close_sound {I : Type w} {Answers : I → Type u}
    {children : (i : I) → Question (Answers i)} {parent : Question B}
    (rule : CompositionRule children parent)
    (solutions : (i : I) → Solution (children i)) :
    parent.accepts (rule.close solutions).val :=
  (rule.close solutions).property

end Thinker
