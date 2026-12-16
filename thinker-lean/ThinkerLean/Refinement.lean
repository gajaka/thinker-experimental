import ThinkerLean.Transfer

namespace Thinker.Refinement

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

/-- The four Riders of refinement: a declared change, explicit assumptions,
a proposed answer recovery, and its fixed mathematical proof obligation.
The prose itself is not formally interpreted. -/
structure Proposal (old : Question A) (new : Question B) where
  change : String
  assumptions : Prop
  recover : B → A

def Obligation {old : Question A} {new : Question B} (p : Proposal old new) : Prop :=
  p.assumptions → ∀ b, new.accepts b → old.accepts (p.recover b)

/-- A justified conditional contract, not evidence that its assumption holds. -/
structure Certified {old : Question A} {new : Question B} (p : Proposal old new) : Prop where
  proof : Obligation p

def recoverTransfer {old : Question A} {new : Question B}
    (p : Proposal old new) (cert : Certified p) (ha : p.assumptions) : Transfer new old :=
  ⟨p.recover, cert.proof ha⟩

theorem recovered_answer_sound {old : Question A} {new : Question B}
    (p : Proposal old new) (cert : Certified p) (ha : p.assumptions)
    (b : B) (hb : new.accepts b) : old.accepts (p.recover b) := cert.proof ha b hb

theorem recovered_solution_exists {old : Question A} {new : Question B}
    (p : Proposal old new) (cert : Certified p) (ha : p.assumptions)
    (hn : HasAnswer new) : HasAnswer old :=
  (recoverTransfer p cert ha).preserves_answerability hn

/-- Meaningfully stronger than two arbitrary answer maps: valid answers round-trip. -/
structure AnswerIso (old : Question A) (new : Question B) where
  forward : Transfer old new
  backward : Transfer new old
  old_roundtrip : ∀ a, old.accepts a → backward.map (forward.map a) = a
  new_roundtrip : ∀ b, new.accepts b → forward.map (backward.map b) = b

def AnswerIso.identity (q : Question A) : AnswerIso q q :=
  ⟨Transfer.identity q, Transfer.identity q, fun _ _ => rfl, fun _ _ => rfl⟩

def AnswerIso.symm {old : Question A} {new : Question B} (h : AnswerIso old new) :
    AnswerIso new old := ⟨h.backward, h.forward, h.new_roundtrip, h.old_roundtrip⟩

def AnswerIso.comp {q : Question A} {r : Question B} {s : Question C}
    (f : AnswerIso q r) (g : AnswerIso r s) : AnswerIso q s where
  forward := f.forward.comp g.forward
  backward := g.backward.comp f.backward
  old_roundtrip a ha := by
    change f.backward.map (g.backward.map (g.forward.map (f.forward.map a))) = a
    rw [g.old_roundtrip _ (f.forward.sound a ha), f.old_roundtrip a ha]
  new_roundtrip c hc := by
    change g.forward.map (f.forward.map (f.backward.map (g.backward.map c))) = c
    rw [f.new_roundtrip _ (g.backward.sound c hc), g.new_roundtrip c hc]

theorem iso_preserves_answerability {old : Question A} {new : Question B}
    (h : AnswerIso old new) : HasAnswer old ↔ HasAnswer new :=
  ⟨h.forward.preserves_answerability, h.backward.preserves_answerability⟩

theorem iso_forward_injective_on_answers {old : Question A} {new : Question B}
    (h : AnswerIso old new) {a b : A} (ha : old.accepts a) (hb : old.accepts b)
    (same : h.forward.map a = h.forward.map b) : a = b := by
  have eq := congrArg h.backward.map same
  rw [h.old_roundtrip a ha, h.old_roundtrip b hb] at eq
  exact eq

inductive Disposition where
  | replace
  | implement
  | branch
  | alternative
  deriving DecidableEq, Repr

def Disposition.hidesOld : Disposition → Bool
  | .replace | .implement => true
  | .branch | .alternative => false

/-- Routing authority is evidence, not a user-supplied success flag.
A branch may retain a conditionally justified proposal without discharging it. -/
inductive Admission {old : Question A} {new : Question B}
    (p : Proposal old new) (cert : Certified p) where
  | replace (ha : p.assumptions) (iso : AnswerIso old new)
      (sameRecovery : iso.backward.map = p.recover)
  | implement (ha : p.assumptions)
  | branch
  | alternative (ha : p.assumptions)

def Admission.disposition {old : Question A} {new : Question B}
    {p : Proposal old new} {cert : Certified p} : Admission p cert → Disposition
  | .replace _ _ _ => .replace
  | .implement _ => .implement
  | .branch => .branch
  | .alternative _ => .alternative

theorem hiding_requires_discharged_assumptions {old : Question A} {new : Question B}
    {p : Proposal old new} {cert : Certified p} (a : Admission p cert)
    (h : a.disposition.hidesOld = true) : p.assumptions := by
  cases a with
  | replace ha _ _ => exact ha
  | implement ha => exact ha
  | branch => cases h
  | alternative _ => cases h

theorem hiding_preserves_usable_answer {old : Question A} {new : Question B}
    {p : Proposal old new} {cert : Certified p} (a : Admission p cert)
    (h : a.disposition.hidesOld = true) (b : B) (hb : new.accepts b) :
    old.accepts (p.recover b) := cert.proof (hiding_requires_discharged_assumptions a h) b hb

theorem refuted_assumptions_cannot_hide {old : Question A} {new : Question B}
    {p : Proposal old new} {cert : Certified p} (a : Admission p cert)
    (h : ¬ p.assumptions) : a.disposition.hidesOld ≠ true :=
  fun hides => h (hiding_requires_discharged_assumptions a hides)

theorem replacement_has_roundtrip {old : Question A} {new : Question B}
    {p : Proposal old new} {cert : Certified p} (a : Admission p cert)
    (h : a.disposition = .replace) :
    ∃ iso : AnswerIso old new, iso.backward.map = p.recover := by
  cases a with
  | replace _ iso same => exact ⟨iso, same⟩
  | implement _ => cases h
  | branch => cases h
  | alternative _ => cases h

/-- Consecutive refinements accumulate assumptions instead of forgetting them. -/
def compose {old : Question A} {mid : Question B} {new : Question C}
    (p : Proposal old mid) (q : Proposal mid new) : Proposal old new where
  change := p.change ++ " ; " ++ q.change
  assumptions := p.assumptions ∧ q.assumptions
  recover := fun c => p.recover (q.recover c)

theorem compose_certified {old : Question A} {mid : Question B} {new : Question C}
    (p : Proposal old mid) (q : Proposal mid new) (hp : Certified p) (hq : Certified q) :
    Certified (compose p q) :=
  ⟨fun h c hc => hp.proof h.1 _ (hq.proof h.2 c hc)⟩

theorem composed_recovery {old : Question A} {mid : Question B} {new : Question C}
    (p : Proposal old mid) (q : Proposal mid new) (c : C) :
    (compose p q).recover c = p.recover (q.recover c) := rfl

/-- Narrowing a universal domain needs an explicit coverage bridge to recover
an answer to the original question. Restriction alone runs the other way. -/
def restrictedProposal {W : Type w} (small large : W → Prop) (spec : W → A → Prop) :
    Proposal (under large spec) (under small spec) where
  change := "Restrict a universal domain; retain the coverage obligation for the original question."
  assumptions := ∀ x, large x → small x
  recover := id

theorem restrictedProposal_certified {W : Type w}
    (small large : W → Prop) (spec : W → A → Prop) :
    Certified (restrictedProposal small large spec) :=
  ⟨fun coverage _a ha x hx => ha x (coverage x hx)⟩

/-- A concrete implementation must simulate the declared abstract operation. -/
def OperationRefines (observe : B → A) (abstract : A → A) (concrete : B → B) : Prop :=
  ∀ x, observe (concrete x) = abstract (observe x)

theorem operation_refinement_comp {observe : B → A} {decode : C → B}
    {abstract : A → A} {middle : B → B} {concrete : C → C}
    (h : OperationRefines observe abstract middle) (k : OperationRefines decode middle concrete) :
    OperationRefines (fun x => observe (decode x)) abstract concrete := by
  intro x
  exact (congrArg observe (k x)).trans (h (decode x))

def refinedOperation (I : A → Prop) (f : A → A) (closed : ∀ x, I x → I (f x)) :
    {x // I x} → {x // I x} := fun x => ⟨f x.val, closed x.val x.property⟩

theorem refined_operation_commutes (I : A → Prop) (f : A → A)
    (closed : ∀ x, I x → I (f x)) :
    OperationRefines Subtype.val f (refinedOperation I f closed) := fun _ => rfl

theorem commuting_lift_requires_preservation (I : A → Prop) (f : A → A)
    (g : {x // I x} → {x // I x}) (h : OperationRefines Subtype.val f g) :
    ∀ x, I x → I (f x) := by
  intro x hx
  have valid := (g ⟨x, hx⟩).property
  rw [h ⟨x, hx⟩] at valid
  exact valid

theorem operation_invariant_transfer {observe : B → A}
    {abstract : A → A} {concrete : B → B} (h : OperationRefines observe abstract concrete)
    (I : A → Prop) (preserved : ∀ x, I x → I (abstract x)) :
    ∀ x, I (observe x) → I (observe (concrete x)) := by
  intro x hx
  rw [h x]
  exact preserved _ hx

end Thinker.Refinement
