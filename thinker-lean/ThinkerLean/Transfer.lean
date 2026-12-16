import ThinkerLean.Core

namespace Thinker

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- A directed transformation of answers with an explicit preservation proof. -/
structure Transfer (q : Question A) (r : Question B) where
  map : A → B
  sound : ∀ a, q.accepts a → r.accepts (map a)

namespace Transfer

def identity (q : Question A) : Transfer q q := ⟨id, fun _ h => h⟩

def comp {q : Question A} {r : Question B} {s : Question C}
    (f : Transfer q r) (g : Transfer r s) : Transfer q s :=
  ⟨fun a => g.map (f.map a), fun a h => g.sound (f.map a) (f.sound a h)⟩

def apply {q : Question A} {r : Question B} (f : Transfer q r)
    (a : Solution q) : Solution r := ⟨f.map a.val, f.sound a.val a.property⟩

theorem preserves_answerability {q : Question A} {r : Question B}
    (f : Transfer q r) (h : HasAnswer q) : HasAnswer r := by
  obtain ⟨a, ha⟩ := h
  exact ⟨f.map a, f.sound a ha⟩

theorem comp_assoc {q : Question A} {r : Question B} {s : Question C} {t : Question D}
    (f : Transfer q r) (g : Transfer r s) (h : Transfer s t) (a : A) :
    ((f.comp g).comp h).map a = (f.comp (g.comp h)).map a := rfl

theorem identity_left {q : Question A} {r : Question B} (f : Transfer q r) (a : A) :
    ((identity q).comp f).map a = f.map a := rfl

theorem identity_right {q : Question A} {r : Question B} (f : Transfer q r) (a : A) :
    (f.comp (identity r)).map a = f.map a := rfl

end Transfer

def MutualTransfer (q r : Question A) : Prop :=
  Nonempty (Transfer q r) ∧ Nonempty (Transfer r q)

theorem mutualTransfer_equivalence : Equivalence (MutualTransfer (A := A)) := by
  constructor
  · intro q
    exact ⟨⟨Transfer.identity q⟩, ⟨Transfer.identity q⟩⟩
  · intro q r h
    exact ⟨h.2, h.1⟩
  · intro q r s hqr hrs
    obtain ⟨⟨f⟩, ⟨g⟩⟩ := hqr
    obtain ⟨⟨h⟩, ⟨k⟩⟩ := hrs
    exact ⟨⟨f.comp h⟩, ⟨k.comp g⟩⟩

theorem sameAnswers_implies_mutualTransfer {q r : Question A} (h : SameAnswers q r) :
    MutualTransfer q r :=
  ⟨⟨⟨id, fun a ha => (h a).mp ha⟩⟩, ⟨⟨id, fun a ha => (h a).mpr ha⟩⟩⟩

/-- Universal contracts transfer from a larger domain to a smaller one. -/
def restrictUniversal {W : Type v} {small large : W → Prop} (spec : W → A → Prop)
    (included : ∀ w, small w → large w) :
    Transfer (under large spec) (under small spec) :=
  ⟨id, fun _a ha w hw => ha w (included w hw)⟩

/-- Witness contracts transfer in the other direction, retaining the witness. -/
def enlargeWitness {small large : A → Prop} (property : A → Prop)
    (included : ∀ a, small a → large a) :
    Transfer (witnessQuestion small property) (witnessQuestion large property) :=
  ⟨id, fun a ha => ⟨included a ha.1, ha.2⟩⟩

end Thinker
