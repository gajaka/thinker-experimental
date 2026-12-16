import ThinkerLean.Information

namespace Thinker.QuestionAlgebra

universe u v w
variable {W : Type u} {V : Type v} {A : Type w}

/-- An information class, represented by the equivalence of indistinguishable worlds.
Artifact identity, purpose, cost and evidence are not quotiented here. -/
structure Partition (W : Type u) where
  same : W → W → Prop
  lawful : Equivalence same

theorem partition_ext {p q : Partition W} (h : ∀ x y, p.same x y ↔ q.same x y) :
    p = q := by
  have relations : p.same = q.same := funext fun x => funext fun y => propext (h x y)
  cases p
  cases q
  cases relations
  rfl

def Refines (p q : Partition W) : Prop := ∀ x y, p.same x y → q.same x y

theorem refines_refl (p : Partition W) : Refines p p := fun _ _ h => h
theorem refines_trans {p q r : Partition W} (h : Refines p q) (k : Refines q r) :
    Refines p r := fun x y eq => k x y (h x y eq)
theorem refines_antisymm {p q : Partition W} (h : Refines p q) (k : Refines q p) :
    p = q := partition_ext fun x y => ⟨h x y, k x y⟩

def kernel (q : W → A) : Partition W :=
  ⟨fun x y => q x = q y, ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

def inContext (C : W → Prop) (q : W → A) : Partition {w // C w} :=
  kernel (fun w => q w.val)

theorem refines_inContext_iff {C : W → Prop} {q : W → V} {r : W → A} :
    Refines (inContext C q) (inContext C r) ↔ Information.Determines C q r := by
  constructor
  · intro h x y hx hy eq
    exact h ⟨x, hx⟩ ⟨y, hy⟩ eq
  · intro h x y eq
    exact h x.val y.val x.property y.property eq

theorem sameInformation_iff_equal_partitions {C : W → Prop} {q : W → V} {r : W → A} :
    Information.SameInformation C q r ↔ inContext C q = inContext C r := by
  constructor
  · rintro ⟨h, k⟩
    exact refines_antisymm (refines_inContext_iff.mpr h) (refines_inContext_iff.mpr k)
  · intro eq
    constructor
    · apply refines_inContext_iff.mp
      rw [eq]
      exact refines_refl _
    · apply refines_inContext_iff.mp
      rw [eq]
      exact refines_refl _

def asSetoid (p : Partition W) : Setoid W := ⟨p.same, p.lawful⟩
def label (p : Partition W) (x : W) : Quotient (asSetoid p) :=
  Quotient.mk (asSetoid p) x

/-- Every partition is the information kernel of a quotient-valued inquiry. -/
theorem kernel_label (p : Partition W) : kernel (label p) = p := by
  apply partition_ext
  intro x y
  exact ⟨@Quotient.exact W (asSetoid p) x y, @Quotient.sound W (asSetoid p) x y⟩

/-- An answer constant on information cells can be reconstructed from their label. -/
def reconstruct (p : Partition W) (q : W → A) (h : Refines p (kernel q)) :
    Quotient (asSetoid p) → A :=
  Quotient.lift q (fun x y eq => h x y eq)

theorem reconstruct_exact (p : Partition W) (q : W → A)
    (h : Refines p (kernel q)) (x : W) : reconstruct p q h (label p x) = q x := rfl

theorem determines_iff_reconstructible (p : Partition W) (q : W → A) :
    Refines p (kernel q) ↔
      ∃ f : Quotient (asSetoid p) → A, ∀ x, f (label p x) = q x := by
  constructor
  · intro h
    exact ⟨reconstruct p q h, reconstruct_exact p q h⟩
  · rintro ⟨f, exactAnswer⟩ x y same
    have eq : label p x = label p y := @Quotient.sound W (asSetoid p) x y same
    exact (exactAnswer x).symm.trans ((congrArg f eq).trans (exactAnswer y))

theorem reconstruction_unique (p : Partition W) (q : W → A)
    (f g : Quotient (asSetoid p) → A)
    (hf : ∀ x, f (label p x) = q x) (hg : ∀ x, g (label p x) = q x) : f = g := by
  funext cell
  exact Quotient.inductionOn cell (fun x => (hf x).trans (hg x).symm)

def finest : Partition W :=
  ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩
def coarsest : Partition W :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩

theorem finest_refines (p : Partition W) : Refines finest p := by
  intro x y h
  cases h
  exact p.lawful.refl x
theorem refines_coarsest (p : Partition W) : Refines p coarsest := fun _ _ _ => trivial

/-- Joint inquiry: retain both answers. Its indistinguishability is intersection. -/
def joint (p q : Partition W) : Partition W :=
  ⟨fun x y => p.same x y ∧ q.same x y,
   ⟨fun x => ⟨p.lawful.refl x, q.lawful.refl x⟩,
    fun h => ⟨p.lawful.symm h.1, q.lawful.symm h.2⟩,
    fun h k => ⟨p.lawful.trans h.1 k.1, q.lawful.trans h.2 k.2⟩⟩⟩

theorem joint_kernels (q : W → V) (r : W → A) :
    kernel (Information.joint q r) = joint (kernel q) (kernel r) := by
  apply partition_ext
  intro x y
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

theorem joint_refines_left (p q : Partition W) : Refines (joint p q) p :=
  fun _ _ h => h.1
theorem joint_refines_right (p q : Partition W) : Refines (joint p q) q :=
  fun _ _ h => h.2
theorem refines_joint_iff {p q r : Partition W} :
    Refines r (joint p q) ↔ Refines r p ∧ Refines r q := by
  constructor
  · intro h
    exact ⟨refines_trans h (joint_refines_left p q), refines_trans h (joint_refines_right p q)⟩
  · rintro ⟨h, k⟩ x y eq
    exact ⟨h x y eq, k x y eq⟩

/-- Equivalence closure is essential: union alone need not be transitive. -/
inductive Chain (p q : Partition W) : W → W → Prop
  | refl (x : W) : Chain p q x x
  | left {x y : W} : p.same x y → Chain p q x y
  | right {x y : W} : q.same x y → Chain p q x y
  | symm {x y : W} : Chain p q x y → Chain p q y x
  | trans {x y z : W} : Chain p q x y → Chain p q y z → Chain p q x z

/-- Most informative distinction that either inquiry can determine separately. -/
def common (p q : Partition W) : Partition W :=
  ⟨Chain p q, ⟨Chain.refl, fun h => Chain.symm h, fun h k => Chain.trans h k⟩⟩

theorem left_refines_common (p q : Partition W) : Refines p (common p q) :=
  fun _ _ h => Chain.left h
theorem right_refines_common (p q : Partition W) : Refines q (common p q) :=
  fun _ _ h => Chain.right h

theorem common_refines_iff {p q r : Partition W} :
    Refines (common p q) r ↔ Refines p r ∧ Refines q r := by
  constructor
  · intro h
    exact ⟨refines_trans (left_refines_common p q) h, refines_trans (right_refines_common p q) h⟩
  · rintro ⟨hp, hq⟩ x y path
    induction path with
    | refl x => exact r.lawful.refl x
    | left h => exact hp _ _ h
    | right h => exact hq _ _ h
    | symm _ ih => exact r.lawful.symm ih
    | trans _ _ ih jk => exact r.lawful.trans ih jk

theorem joint_comm (p q : Partition W) : joint p q = joint q p :=
  partition_ext fun _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
theorem joint_assoc (p q r : Partition W) :
    joint (joint p q) r = joint p (joint q r) :=
  partition_ext fun _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩,
                            fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
theorem joint_idempotent (p : Partition W) : joint p p = p :=
  partition_ext fun _ _ => ⟨And.left, fun h => ⟨h, h⟩⟩

theorem common_comm (p q : Partition W) : common p q = common q p :=
  refines_antisymm
    (common_refines_iff.mpr ⟨right_refines_common q p, left_refines_common q p⟩)
    (common_refines_iff.mpr ⟨right_refines_common p q, left_refines_common p q⟩)
theorem common_assoc (p q r : Partition W) :
    common (common p q) r = common p (common q r) := by
  apply refines_antisymm
  · apply common_refines_iff.mpr
    constructor
    · exact common_refines_iff.mpr ⟨left_refines_common _ _,
        refines_trans (left_refines_common q r) (right_refines_common _ _)⟩
    · exact refines_trans (right_refines_common q r) (right_refines_common _ _)
  · apply common_refines_iff.mpr
    constructor
    · exact refines_trans (left_refines_common p q) (left_refines_common _ _)
    · exact common_refines_iff.mpr
        ⟨refines_trans (right_refines_common p q) (left_refines_common _ _),
          right_refines_common _ _⟩
theorem common_idempotent (p : Partition W) : common p p = p :=
  refines_antisymm (common_refines_iff.mpr ⟨refines_refl p, refines_refl p⟩)
    (left_refines_common p p)

theorem joint_absorbs_common (p q : Partition W) : joint p (common p q) = p :=
  refines_antisymm (joint_refines_left _ _)
    (refines_joint_iff.mpr ⟨refines_refl p, left_refines_common p q⟩)
theorem common_absorbs_joint (p q : Partition W) : common p (joint p q) = p :=
  refines_antisymm (common_refines_iff.mpr ⟨refines_refl p, joint_refines_left p q⟩)
    (left_refines_common _ _)

theorem joint_coarsest (p : Partition W) : joint p coarsest = p :=
  refines_antisymm (joint_refines_left _ _)
    (refines_joint_iff.mpr ⟨refines_refl p, refines_coarsest p⟩)
theorem joint_finest (p : Partition W) : joint p finest = finest :=
  refines_antisymm (joint_refines_right _ _) (finest_refines _)
theorem common_finest (p : Partition W) : common p finest = p :=
  refines_antisymm (common_refines_iff.mpr ⟨refines_refl p, finest_refines p⟩)
    (left_refines_common _ _)
theorem common_coarsest (p : Partition W) : common p coarsest = coarsest :=
  refines_antisymm (refines_coarsest _) (right_refines_common _ _)

theorem joint_monotone {p q r s : Partition W} (h : Refines p r) (k : Refines q s) :
    Refines (joint p q) (joint r s) :=
  refines_joint_iff.mpr ⟨refines_trans (joint_refines_left _ _) h,
                         refines_trans (joint_refines_right _ _) k⟩
theorem common_monotone {p q r s : Partition W} (h : Refines p r) (k : Refines q s) :
    Refines (common p q) (common r s) :=
  common_refines_iff.mpr ⟨refines_trans h (left_refines_common _ _),
                          refines_trans k (right_refines_common _ _)⟩

theorem joint_eq_left_iff {p q : Partition W} : joint p q = p ↔ Refines p q := by
  constructor
  · intro h
    have result := joint_refines_right p q
    rw [h] at result
    exact result
  · intro h
    exact refines_antisymm (joint_refines_left _ _)
      (refines_joint_iff.mpr ⟨refines_refl p, h⟩)

theorem new_distinction_iff_joint_changes_information {C : W → Prop}
    {known : W → V} {q : W → A} :
    Information.NewDistinction C known q ↔
      joint (inContext C known) (inContext C q) ≠ inContext C known := by
  rw [Information.newDistinction_iff_not_determined]
  exact not_congr (joint_eq_left_iff.trans refines_inContext_iff).symm

/-- Transport a partition along a world map, including restriction to a subtype. -/
def pullback (f : V → W) (p : Partition W) : Partition V :=
  ⟨fun x y => p.same (f x) (f y),
   ⟨fun x => p.lawful.refl (f x), fun h => p.lawful.symm h,
     fun h k => p.lawful.trans h k⟩⟩

theorem pullback_identity (p : Partition W) : pullback id p = p := rfl
theorem pullback_composition {T : Type w} (f : V → W) (g : T → V) (p : Partition W) :
    pullback g (pullback f p) = pullback (fun x => f (g x)) p := rfl
theorem pullback_joint (f : V → W) (p q : Partition W) :
    pullback f (joint p q) = joint (pullback f p) (pullback f q) := rfl
theorem pullback_monotone (f : V → W) {p q : Partition W} (h : Refines p q) :
    Refines (pullback f p) (pullback f q) := fun x y eq => h (f x) (f y) eq

/-- In general this is only one direction; restriction need not preserve common information. -/
theorem common_pullbacks_refine_pullback_common (f : V → W) (p q : Partition W) :
    Refines (common (pullback f p) (pullback f q)) (pullback f (common p q)) :=
  common_refines_iff.mpr
    ⟨pullback_monotone f (left_refines_common p q),
      pullback_monotone f (right_refines_common p q)⟩

end Thinker.QuestionAlgebra
