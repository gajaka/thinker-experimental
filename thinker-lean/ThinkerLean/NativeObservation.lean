import ThinkerLean.ExecutionCycle

/-! Executable handlers for exact finite observations. Reported measurements
are assumptions about the real world, not facts proved by this module. -/
namespace Thinker.NativeObservation

open ExecutionCycle

structure Study where
  question : Spec
  probes : List String
  available : List Nat
  deriving Repr, DecidableEq

structure Observation where
  id : String
  probe : Nat
  value : String
  source : String
  deriving Repr, DecidableEq

structure Knowledge where
  observations : List Observation
  analysis : Option Relation
  answer : Option (List String)
  deriving Repr, DecidableEq

def initial : Knowledge := ⟨[], none, none⟩

def agrees (o : Observation) (row : Row) : Bool :=
  row.left[o.probe]? == some o.value

def active (study : Study) (k : Knowledge) : List Row :=
  study.question.rows.filter fun row => k.observations.all (fun o => agrees o row)

def comparisonSpec (study : Study) (k : Knowledge) : Spec :=
  { study.question with rows := active study k }

def Consensus (rows : List Row) (answer : List String) : Prop :=
  rows ≠ [] ∧ ∀ row ∈ rows, row.right = answer

def commonAnswer : List Row → Option (List String)
  | [] => none
  | row :: rest =>
    if rest.all (fun other => other.right == row.right) then some row.right else none

theorem commonAnswer_correct (rows : List Row) (answer : List String) :
    commonAnswer rows = some answer ↔ Consensus rows answer := by
  cases rows with
  | nil => simp [commonAnswer, Consensus]
  | cons row rest =>
    simp only [commonAnswer, Consensus, List.cons_ne_nil, ne_eq, not_false_eq_true,
      true_and, List.mem_cons, forall_eq_or_imp, List.all_eq_true, beq_iff_eq]
    split
    next h =>
      constructor
      · intro eq; cases eq; exact ⟨rfl, h⟩
      · intro h'; exact congrArg some h'.1
    next h =>
      constructor
      · intro no; cases no
      · intro yes
        apply False.elim
        apply h
        intro x hx
        exact (yes.2 x hx).trans yes.1.symm

def Good (study : Study) (k : Knowledge) : Prop :=
  active study k ≠ [] ∧
  (∀ r, k.analysis = some r → Accepts (comparisonSpec study k) r) ∧
  (∀ a, k.answer = some a → Consensus (active study k) a)

theorem initial_good (study : Study) (nonempty : study.question.rows ≠ []) :
    Good study initial := by
  refine ⟨?_, by simp [initial], by simp [initial]⟩
  have same : active study initial = study.question.rows :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [same]
  exact nonempty

theorem mem_active (study : Study) (k : Knowledge) (row : Row) :
    row ∈ active study k ↔
      row ∈ study.question.rows ∧ ∀ o ∈ k.observations, agrees o row = true := by
  simp [active, List.all_eq_true]

theorem truthful_world_retained (study : Study) (k : Knowledge) (world : Row)
    (covered : world ∈ study.question.rows)
    (truthful : ∀ o ∈ k.observations, world.left[o.probe]? = some o.value) :
    world ∈ active study k := by
  apply (mem_active study k world).mpr
  exact ⟨covered, fun o ho => by simp [agrees, truthful o ho]⟩

theorem answer_correct_for_truthful_world (study : Study) (k : Knowledge)
    (good : Good study k) (world : Row) (covered : world ∈ study.question.rows)
    (truthful : ∀ o ∈ k.observations, world.left[o.probe]? = some o.value)
    (a : List String) (answered : k.answer = some a) : world.right = a :=
  (good.2.2 a answered).2 world (truthful_world_retained study k world covered truthful)

def afterObservation (k : Knowledge) (o : Observation) : Knowledge :=
  ⟨k.observations ++ [o], none, none⟩

theorem active_after_observation (study : Study) (k : Knowledge) (o : Observation) :
    active study (afterObservation k o) = (active study k).filter (agrees o) := by
  simp [active, afterObservation, List.all_append, List.filter_filter, Bool.and_comm]

theorem observation_cannot_add_worlds (study : Study) (k : Knowledge) (o : Observation)
    (world : Row) (h : world ∈ active study (afterObservation k o)) :
    world ∈ active study k := by
  rw [active_after_observation] at h
  exact (List.mem_filter.mp h).1

theorem observation_invalidates_cached_analysis (k : Knowledge) (o : Observation) :
    (afterObservation k o).analysis = none := rfl

def recordable (study : Study) (k : Knowledge) (o : Observation) : Bool :=
  study.available.contains o.probe && (o.probe < study.probes.length) &&
  !o.id.trimAscii.toString.isEmpty && !o.value.trimAscii.toString.isEmpty &&
  !o.source.trimAscii.toString.isEmpty &&
  !(k.observations.any (fun old => old.id == o.id || old.probe == o.probe))

inductive Action where
  | compare (claimed : Option Relation)
  | record (observation : Observation)
  | establish (claimed : Option (List String))
  deriving Repr, DecidableEq

inductive Reply where
  | compared (relation : Relation)
  | recorded (observation : Observation)
  | established (answer : List String)
  deriving Repr, DecidableEq

def ReplyValid (study : Study) (before : Knowledge) : Reply → Prop
  | .compared r => Accepts (comparisonSpec study before) r
  | .recorded o => recordable study before o = true ∧
      active study (afterObservation before o) ≠ []
  | .established a => Consensus (active study before) a

def compareMaps (study : Study) (k : Knowledge) (claim : Option Relation) :
    Except String (Knowledge × Reply) :=
  match evaluate (comparisonSpec study k) with
  | none => .error "empty_domain"
  | some r =>
    if claim = none ∨ claim = some r then
      .ok ({ k with analysis := some r }, .compared r)
    else .error "incorrect_claim"

def recordObservation (study : Study) (k : Knowledge) (o : Observation) :
    Except String (Knowledge × Reply) :=
  if recordable study k o then
    if active study (afterObservation k o) = [] then .error "inconsistent_observation"
    else .ok (afterObservation k o, .recorded o)
  else .error "invalid_observation"

def establish (study : Study) (k : Knowledge) (claim : Option (List String)) :
    Except String (Knowledge × Reply) :=
  match commonAnswer (active study k) with
  | none => .error "unresolved_target"
  | some a =>
    if claim = none ∨ claim = some a then
      .ok ({ k with answer := some a }, .established a)
    else .error "incorrect_claim"

def execute (study : Study) (k : Knowledge) : Action → Except String (Knowledge × Reply)
  | .compare claim => compareMaps study k claim
  | .record o => recordObservation study k o
  | .establish claim => establish study k claim

theorem compareMaps_sound (study : Study) (k : Knowledge) (claim : Option Relation)
    (next : Knowledge) (reply : Reply) (good : Good study k)
    (h : compareMaps study k claim = .ok (next, reply)) :
    Good study next ∧ ReplyValid study k reply := by
  unfold compareMaps at h
  split at h
  next _ => contradiction
  next r hr =>
    split at h
    next _ =>
      cases h
      have valid := (evaluate_correct (comparisonSpec study k) r).mp hr
      refine ⟨⟨good.1, ?_, good.2.2⟩, valid⟩
      intro value eq
      cases eq
      exact valid
    next _ => contradiction

theorem recordObservation_sound (study : Study) (k : Knowledge) (o : Observation)
    (next : Knowledge) (reply : Reply)
    (h : recordObservation study k o = .ok (next, reply)) :
    Good study next ∧ ReplyValid study k reply := by
  unfold recordObservation at h
  split at h
  next admitted =>
    split at h
    next _ => contradiction
    next feasible =>
      cases h
      refine ⟨?_, ⟨admitted, feasible⟩⟩
      exact ⟨feasible, by simp [afterObservation], by simp [afterObservation]⟩
  next _ => contradiction

theorem establish_sound (study : Study) (k : Knowledge) (claim : Option (List String))
    (next : Knowledge) (reply : Reply) (good : Good study k)
    (h : establish study k claim = .ok (next, reply)) :
    Good study next ∧ ReplyValid study k reply := by
  unfold establish at h
  split at h
  next _ => contradiction
  next a ha =>
    split at h
    next _ =>
      cases h
      have valid := (commonAnswer_correct (active study k) a).mp ha
      refine ⟨⟨good.1, good.2.1, ?_⟩, valid⟩
      intro value eq
      cases eq
      exact valid
    next _ => contradiction

theorem execute_sound (study : Study) (k : Knowledge) (action : Action)
    (next : Knowledge) (reply : Reply) (good : Good study k)
    (h : execute study k action = .ok (next, reply)) :
    Good study next ∧ ReplyValid study k reply := by
  cases action with
  | compare claim => exact compareMaps_sound study k claim next reply good h
  | record o => exact recordObservation_sound study k o next reply h
  | establish claim => exact establish_sound study k claim next reply good h

end Thinker.NativeObservation
