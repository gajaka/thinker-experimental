import ThinkerLean.QuestionAlgebra

namespace Thinker.QuestionSubalgebra
open QuestionAlgebra

universe u v w
variable {W : Type u} {V : Type v} {I : Type w}

/-- A Boolean subalgebra of predicates, with pointwise logical operations.
This is not a semiring-valued Mathlib Subalgebra or an algebra of artifact IDs. -/
structure PredicateSubalgebra (W : Type u) where
  contains : (W → Prop) → Prop
  top_mem : contains (fun _ => True)
  bot_mem : contains (fun _ => False)
  not_mem : ∀ f, contains f → contains (fun x => ¬ f x)
  and_mem : ∀ f g, contains f → contains g → contains (fun x => f x ∧ g x)
  or_mem : ∀ f g, contains f → contains g → contains (fun x => f x ∨ g x)

def Included (B D : PredicateSubalgebra W) : Prop := ∀ f, B.contains f → D.contains f

theorem subalgebra_ext {B D : PredicateSubalgebra W}
    (h : ∀ f, B.contains f ↔ D.contains f) : B = D := by
  have eq : B.contains = D.contains := funext fun f => propext (h f)
  cases B
  cases D
  cases eq
  rfl

/-- Predicates constant on the retained information classes. -/
def questions (p : Partition W) : PredicateSubalgebra W where
  contains f := Refines p (kernel f)
  top_mem := fun _ _ _ => rfl
  bot_mem := fun _ _ _ => rfl
  not_mem f hf := fun x y same => by change (¬ f x) = (¬ f y); rw [hf x y same]
  and_mem f g hf hg := fun x y same => by
    change (f x ∧ g x) = (f y ∧ g y)
    rw [hf x y same, hg x y same]
  or_mem f g hf hg := fun x y same => by
    change (f x ∨ g x) = (f y ∨ g y)
    rw [hf x y same, hg x y same]

theorem mem_questions_iff (p : Partition W) (f : W → Prop) :
    (questions p).contains f ↔ ∀ x y, p.same x y → (f x ↔ f y) := by
  constructor
  · intro h x y same
    exact Iff.of_eq (h x y same)
  · intro h x y same
    exact propext (h x y same)

theorem mem_questions_iff_factors (p : Partition W) (f : W → Prop) :
    (questions p).contains f ↔
      ∃ g : Quotient (asSetoid p) → Prop, ∀ x, g (label p x) = f x :=
  determines_iff_reconstructible p f

/-- A supplied view gives the same predicate algebra as its information kernel.
The constructed predicate is false on unreachable view values. -/
theorem mem_view_iff_factors (view : W → V) (f : W → Prop) :
    (questions (kernel view)).contains f ↔
      ∃ g : V → Prop, ∀ x, g (view x) ↔ f x := by
  constructor
  · intro h
    refine ⟨fun value => ∃ y, view y = value ∧ f y, ?_⟩
    intro x
    constructor
    · rintro ⟨y, same, hy⟩
      exact Eq.mp (h y x same) hy
    · intro hx
      exact ⟨x, rfl, hx⟩
  · rintro ⟨g, hg⟩ x y same
    apply propext
    exact (hg x).symm.trans ((Iff.of_eq (congrArg g same)).trans (hg y))

theorem forall_mem (p : Partition W) (f : I → W → Prop)
    (hf : ∀ i, (questions p).contains (f i)) :
    (questions p).contains (fun x => ∀ i, f i x) := by
  intro x y same
  apply propext
  exact ⟨fun h i => Eq.mp (hf i x y same) (h i),
    fun h i => Eq.mpr (hf i x y same) (h i)⟩

theorem exists_mem (p : Partition W) (f : I → W → Prop)
    (hf : ∀ i, (questions p).contains (f i)) :
    (questions p).contains (fun x => ∃ i, f i x) := by
  intro x y same
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Eq.mp (hf i x y same) hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Eq.mpr (hf i x y same) hi⟩

/-- The ambient predicate operations are Boolean, unlike the partition lattice. -/
theorem predicate_distributive (f g h : W → Prop) :
    (fun x => f x ∧ (g x ∨ h x)) = (fun x => (f x ∧ g x) ∨ (f x ∧ h x)) := by
  funext x
  exact propext and_or_left

theorem predicate_complement (f : W → Prop) :
    (fun x => f x ∨ ¬ f x) = (fun _ => True) := by
  classical
  funext x
  exact propext ⟨fun _ => trivial, fun _ => Classical.em (f x)⟩

theorem predicate_disjoint_complement (f : W → Prop) :
    (fun x => f x ∧ ¬ f x) = (fun _ => False) := by
  funext x
  exact propext ⟨fun h => h.2 h.1, False.elim⟩

def ObsEq (B : PredicateSubalgebra W) (x y : W) : Prop :=
  ∀ f, B.contains f → f x = f y

theorem class_test_mem (p : Partition W) (a : W) :
    (questions p).contains (fun x => p.same a x) := by
  intro x y same
  apply propext
  exact ⟨fun h => p.lawful.trans h same,
    fun h => p.lawful.trans h (p.lawful.symm same)⟩

theorem obsEq_questions_iff (p : Partition W) (x y : W) :
    ObsEq (questions p) x y ↔ p.same x y := by
  constructor
  · intro h
    exact Eq.mp (h (fun z => p.same x z) (class_test_mem p x)) (p.lawful.refl x)
  · intro same f hf
    exact hf x y same

theorem refines_iff_questions_included (p q : Partition W) :
    Refines p q ↔ Included (questions q) (questions p) := by
  constructor
  · intro h f hf
    exact refines_trans h hf
  · intro h x y same
    apply (obsEq_questions_iff q x y).mp
    intro f hf
    exact h f hf x y same

theorem questions_injective {p q : Partition W} (h : questions p = questions q) : p = q := by
  apply refines_antisymm
  · apply (refines_iff_questions_included p q).mpr
    rw [h]
    exact fun _ hf => hf
  · apply (refines_iff_questions_included q p).mpr
    rw [h]
    exact fun _ hf => hf

/-- All information questions answerable from p, including non-Boolean answers. -/
def QuestionDomain (p : Partition W) (q : Partition W) : Prop := Refines p q

theorem retained_in_domain (p : Partition W) : QuestionDomain p p := refines_refl p
theorem constant_in_domain (p : Partition W) : QuestionDomain p coarsest := refines_coarsest p

theorem domain_closed_joint {p q r : Partition W}
    (hq : QuestionDomain p q) (hr : QuestionDomain p r) : QuestionDomain p (joint q r) :=
  refines_joint_iff.mpr ⟨hq, hr⟩

theorem domain_closed_common {p q r : Partition W}
    (hq : QuestionDomain p q) (_hr : QuestionDomain p r) : QuestionDomain p (common q r) :=
  refines_trans hq (left_refines_common q r)

theorem domain_downward_closed {p q r : Partition W}
    (hq : QuestionDomain p q) (hqr : Refines q r) : QuestionDomain p r :=
  refines_trans hq hqr

theorem predicate_domain_bridge (p : Partition W) (f : W → Prop) :
    (questions p).contains f ↔ QuestionDomain p (kernel f) := Iff.rfl

def intersection (B D : PredicateSubalgebra W) : PredicateSubalgebra W where
  contains f := B.contains f ∧ D.contains f
  top_mem := ⟨B.top_mem, D.top_mem⟩
  bot_mem := ⟨B.bot_mem, D.bot_mem⟩
  not_mem f hf := ⟨B.not_mem f hf.1, D.not_mem f hf.2⟩
  and_mem f g hf hg := ⟨B.and_mem f g hf.1 hg.1, D.and_mem f g hf.2 hg.2⟩
  or_mem f g hf hg := ⟨B.or_mem f g hf.1 hg.1, D.or_mem f g hf.2 hg.2⟩

theorem questions_common (p q : Partition W) :
    questions (common p q) = intersection (questions p) (questions q) :=
  subalgebra_ext fun _ => common_refines_iff

theorem left_included_questions_joint (p q : Partition W) :
    Included (questions p) (questions (joint p q)) :=
  (refines_iff_questions_included _ _).mp (joint_refines_left p q)

theorem right_included_questions_joint (p q : Partition W) :
    Included (questions q) (questions (joint p q)) :=
  (refines_iff_questions_included _ _).mp (joint_refines_right p q)

/-- Pullback changes the world on which a query is asked. -/
def pull (T : W → W) (f : W → Prop) : W → Prop := fun x => f (T x)
def Stable (B : PredicateSubalgebra W) (T : W → W) : Prop :=
  ∀ f, B.contains f → B.contains (pull T f)
def Fixed (B : PredicateSubalgebra W) (T : W → W) : Prop :=
  ∀ f, B.contains f → pull T f = f
def Compatible (p : Partition W) (T : W → W) : Prop :=
  ∀ x y, p.same x y → p.same (T x) (T y)

theorem fixed_implies_stable {B : PredicateSubalgebra W} {T : W → W}
    (h : Fixed B T) : Stable B T := by
  intro f hf
  rw [h f hf]
  exact hf

theorem obsEq_after {B : PredicateSubalgebra W} {T : W → W}
    (h : Stable B T) {x y : W} (same : ObsEq B x y) : ObsEq B (T x) (T y) :=
  fun f hf => same (pull T f) (h f hf)

theorem stable_iff_compatible (p : Partition W) (T : W → W) :
    Stable (questions p) T ↔ Compatible p T := by
  constructor
  · intro h x y same
    exact (obsEq_questions_iff p (T x) (T y)).mp
      (obsEq_after h ((obsEq_questions_iff p x y).mpr same))
  · intro h f hf x y same
    exact hf (T x) (T y) (h x y same)

theorem stable_view_of_commuting (view : W → V) (T : W → W) (reduced : V → V)
    (commute : ∀ x, view (T x) = reduced (view x)) :
    Stable (questions (kernel view)) T := by
  apply (stable_iff_compatible (kernel view) T).mpr
  intro x y same
  exact (commute x).trans ((congrArg reduced same).trans (commute y).symm)

theorem domain_after_step {p q : Partition W} {T : W → W}
    (h : Stable (questions p) T) (hq : QuestionDomain p q) :
    QuestionDomain p (QuestionAlgebra.pullback T q) :=
  fun x y same => hq (T x) (T y) ((stable_iff_compatible p T).mp h x y same)

/-- Adaptive selection also needs to be determined by the retained information. -/
theorem stable_selected_step (p : Partition W) (ops : I → W → W)
    (hops : ∀ i, Stable (questions p) (ops i)) (choose : W → I)
    (hchoose : QuestionDomain p (kernel choose)) :
    Stable (questions p) (fun x => ops (choose x) x) := by
  apply (stable_iff_compatible p _).mpr
  intro x y same
  have selection : choose x = choose y := hchoose x y same
  change p.same (ops (choose x) x) (ops (choose y) y)
  rw [selection]
  exact (stable_iff_compatible p (ops (choose y))).mp (hops (choose y)) x y same

theorem fixed_iff_same_class (p : Partition W) (T : W → W) :
    Fixed (questions p) T ↔ ∀ x, p.same (T x) x := by
  constructor
  · intro h x
    apply (obsEq_questions_iff p (T x) x).mp
    intro f hf
    exact congrFun (h f hf) x
  · intro h f hf
    funext x
    exact hf (T x) x (h x)

def quotientStep (p : Partition W) (T : W → W) (h : Compatible p T) :
  Quotient (asSetoid p) → Quotient (asSetoid p) :=
  Quotient.lift (fun x => label p (T x))
    (fun x y same => @Quotient.sound W (asSetoid p) (T x) (T y) (h x y same))

theorem quotientStep_exact (p : Partition W) (T : W → W) (h : Compatible p T) (x : W) :
    quotientStep p T h (label p x) = label p (T x) := rfl

theorem stable_iff_reduced_step (p : Partition W) (T : W → W) :
    Stable (questions p) T ↔
      ∃ reduced : Quotient (asSetoid p) → Quotient (asSetoid p),
        ∀ x, reduced (label p x) = label p (T x) := by
  rw [stable_iff_compatible]
  constructor
  · intro h
    exact ⟨quotientStep p T h, quotientStep_exact p T h⟩
  · rintro ⟨reduced, commute⟩ x y same
    apply @Quotient.exact W (asSetoid p) (T x) (T y)
    exact (commute x).symm.trans
      ((congrArg reduced (@Quotient.sound W (asSetoid p) x y same)).trans (commute y))

theorem reduced_step_unique (p : Partition W) (T : W → W)
    (a b : Quotient (asSetoid p) → Quotient (asSetoid p))
    (ha : ∀ x, a (label p x) = label p (T x))
    (hb : ∀ x, b (label p x) = label p (T x)) : a = b :=
  reconstruction_unique p (fun x => label p (T x)) a b ha hb

def run (ops : I → W → W) : List I → W → W
  | [], x => x
  | i :: rest, x => run ops rest (ops i x)

theorem stable_run (B : PredicateSubalgebra W) (ops : I → W → W)
    (h : ∀ i, Stable B (ops i)) (word : List I) : Stable B (run ops word) := by
  intro f hf
  induction word with
  | nil => exact hf
  | cons i rest ih => exact h i _ ih

theorem obsEq_run (B : PredicateSubalgebra W) (ops : I → W → W)
    (h : ∀ i, Stable B (ops i)) (word : List I) {x y : W} (same : ObsEq B x y) :
    ObsEq B (run ops word x) (run ops word y) :=
  obsEq_after (stable_run B ops h word) same

theorem answers_after_run (p : Partition W) (ops : I → W → W)
    (h : ∀ i, Stable (questions p) (ops i)) (word : List I)
    (f : W → Prop) (hf : (questions p).contains f)
    {x y : W} (same : p.same x y) : f (run ops word x) ↔ f (run ops word y) :=
  Iff.of_eq (obsEq_run (questions p) ops h word
    ((obsEq_questions_iff p x y).mpr same) f hf)

theorem typed_answers_after_run {A : Type v} (p : Partition W) (ops : I → W → W)
    (h : ∀ i, Stable (questions p) (ops i)) (word : List I)
    (answer : W → A) (ha : QuestionDomain p (kernel answer))
    {x y : W} (same : p.same x y) : answer (run ops word x) = answer (run ops word y) :=
  ha _ _ ((stable_iff_compatible p (run ops word)).mp
    (stable_run (questions p) ops h word) x y same)

/-- A context restriction needs its own preservation proof before iteration. -/
def restrictStep (C : W → Prop) (T : W → W) (closed : ∀ x, C x → C (T x)) :
    {x // C x} → {x // C x} := fun x => ⟨T x.val, closed x.val x.property⟩

/-- Finite derivations from generators using Boolean operations and pullbacks.
This defines the least stable subalgebra, not an efficient search algorithm. -/
inductive Generated (ops : I → W → W) (G : (W → Prop) → Prop) : (W → Prop) → Prop
  | generator (f) : G f → Generated ops G f
  | top : Generated ops G (fun _ => True)
  | bot : Generated ops G (fun _ => False)
  | not (f) : Generated ops G f → Generated ops G (fun x => ¬ f x)
  | and (f g) : Generated ops G f → Generated ops G g → Generated ops G (fun x => f x ∧ g x)
  | or (f g) : Generated ops G f → Generated ops G g → Generated ops G (fun x => f x ∨ g x)
  | preimage (i f) : Generated ops G f → Generated ops G (pull (ops i) f)

def stableHull (ops : I → W → W) (G : (W → Prop) → Prop) : PredicateSubalgebra W where
  contains := Generated ops G
  top_mem := Generated.top
  bot_mem := Generated.bot
  not_mem := Generated.not
  and_mem := Generated.and
  or_mem := Generated.or

theorem generator_mem_hull (ops : I → W → W) (G : (W → Prop) → Prop)
    (f : W → Prop) (hf : G f) : (stableHull ops G).contains f := Generated.generator f hf

theorem stable_hull (ops : I → W → W) (G : (W → Prop) → Prop) (i : I) :
    Stable (stableHull ops G) (ops i) := fun f hf => Generated.preimage i f hf

theorem hull_least (ops : I → W → W) (G : (W → Prop) → Prop)
    (B : PredicateSubalgebra W) (hG : ∀ f, G f → B.contains f)
    (hB : ∀ i, Stable B (ops i)) : Included (stableHull ops G) B := by
  intro f hf
  induction hf with
  | generator f hf => exact hG f hf
  | top => exact B.top_mem
  | bot => exact B.bot_mem
  | not f _ ih => exact B.not_mem f ih
  | and f g _ _ ih jk => exact B.and_mem f g ih jk
  | or f g _ _ ih jk => exact B.or_mem f g ih jk
  | preimage i f _ ih => exact hB i f ih

theorem hull_monotone (ops : I → W → W) (G H : (W → Prop) → Prop)
    (h : ∀ f, G f → H f) : Included (stableHull ops G) (stableHull ops H) :=
  hull_least ops G (stableHull ops H)
    (fun f hf => generator_mem_hull ops H f (h f hf)) (stable_hull ops H)

theorem hull_idempotent (ops : I → W → W) (G : (W → Prop) → Prop) :
    stableHull ops (stableHull ops G).contains = stableHull ops G := by
  apply subalgebra_ext
  intro f
  exact ⟨hull_least ops _ _ (fun _ h => h) (stable_hull ops G) f,
    generator_mem_hull ops _ f⟩

theorem hull_of_stable (B : PredicateSubalgebra W) (ops : I → W → W)
    (hB : ∀ i, Stable B (ops i)) : stableHull ops B.contains = B := by
  apply subalgebra_ext
  intro f
  exact ⟨hull_least ops _ B (fun _ h => h) hB f, generator_mem_hull ops _ f⟩

theorem obsEq_hull_iff_future (ops : I → W → W) (G : (W → Prop) → Prop) (x y : W) :
    ObsEq (stableHull ops G) x y ↔
      ∀ word f, G f → f (run ops word x) = f (run ops word y) := by
  constructor
  · intro h word f hf
    exact h _ (stable_run (stableHull ops G) ops (stable_hull ops G) word f
      (generator_mem_hull ops G f hf))
  · intro future f hf
    induction hf generalizing x y with
    | generator f hf => exact future [] f hf
    | top => rfl
    | bot => rfl
    | not f _ ih =>
        change (¬ f x) = (¬ f y)
        rw [ih x y future]
    | and f g _ _ ih jk =>
        change (f x ∧ g x) = (f y ∧ g y)
        rw [ih x y future, jk x y future]
    | or f g _ _ ih jk =>
        change (f x ∨ g x) = (f y ∨ g y)
        rw [ih x y future, jk x y future]
    | preimage i f _ ih =>
        exact ih (ops i x) (ops i y) (fun word g hg => future (i :: word) g hg)

end Thinker.QuestionSubalgebra
