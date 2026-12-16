import Std

/-! Decision-preserving evidence reduction on a declared finite interpretation model.
The same functions are proved here and used by the native executable. Nothing in
this module translates natural language or proves that the enumerated worlds are
an adequate model of a paper. -/
namespace Thinker.EvidenceReduction

inductive Verdict where
  | supported | contradicted | undetermined
  deriving DecidableEq, BEq, Repr

def verdicts : List Verdict := [.supported, .contradicted, .undetermined]

theorem verdict_mem (v : Verdict) : v ∈ verdicts := by cases v <;> simp [verdicts]

structure Model (P W : Type) where
  worlds : List W
  holds : P → W → Bool
  verdict : W → Verdict
  cost : P → Nat

variable {P W : Type}

def Compatible (m : Model P W) (s : List P) (w : W) : Prop :=
  w ∈ m.worlds ∧ ∀ p ∈ s, m.holds p w = true

def Possible (m : Model P W) (s : List P) (v : Verdict) : Prop :=
  ∃ w, Compatible m s w ∧ m.verdict w = v

def Consistent (m : Model P W) (s : List P) : Prop :=
  ∃ w, Compatible m s w

def Preserves (m : Model P W) (d s : List P) : Prop :=
  (∀ p ∈ s, p ∈ d) ∧ Consistent m d ∧ ∀ v, Possible m s v ↔ Possible m d v

def compatible (m : Model P W) (s : List P) (w : W) : Bool :=
  s.all fun p => m.holds p w

def possible (m : Model P W) (s : List P) (v : Verdict) : Bool :=
  m.worlds.any fun w => compatible m s w && decide (m.verdict w = v)

def consistent (m : Model P W) (s : List P) : Bool :=
  m.worlds.any fun w => compatible m s w

def check [DecidableEq P] (m : Model P W) (d s : List P) : Bool :=
  s.all (fun p => decide (p ∈ d)) && consistent m d &&
    verdicts.all (fun v => decide (possible m s v = possible m d v))

theorem possible_correct (m : Model P W) (s : List P) (v : Verdict) :
    possible m s v = true ↔ Possible m s v := by
  simp [possible, compatible, Possible, Compatible, List.any_eq_true, List.all_eq_true,
    and_assoc]

theorem consistent_correct (m : Model P W) (s : List P) :
    consistent m s = true ↔ Consistent m s := by
  simp [consistent, compatible, Consistent, Compatible, List.any_eq_true, List.all_eq_true]

theorem bool_eq_iff (a b : Bool) : a = b ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

theorem check_correct [DecidableEq P] (m : Model P W) (d s : List P) :
    check m d s = true ↔ Preserves m d s := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    consistent_correct, Preserves]
  constructor
  · rintro ⟨⟨hs, hd⟩, hv⟩
    refine ⟨hs, hd, fun v => ?_⟩
    simpa only [possible_correct] using (bool_eq_iff _ _).mp (hv v (verdict_mem v))
  · rintro ⟨hs, hd, hv⟩
    refine ⟨⟨hs, hd⟩, fun v _ => ?_⟩
    apply (bool_eq_iff _ _).mpr
    simpa only [possible_correct] using hv v

theorem compatible_of_subset (m : Model P W) {s t : List P} {w : W}
    (hst : ∀ p ∈ s, p ∈ t) (h : Compatible m t w) : Compatible m s w :=
  ⟨h.1, fun p hp => h.2 p (hst p hp)⟩

/-- More constraints cannot introduce a new possible verdict in this model. -/
theorem possible_of_subset (m : Model P W) {s t : List P} {v : Verdict}
    (hst : ∀ p ∈ s, p ∈ t) (h : Possible m t v) : Possible m s v := by
  obtain ⟨w, hw, hv⟩ := h
  exact ⟨w, compatible_of_subset m hst hw, hv⟩

theorem preserves_refl (m : Model P W) (d : List P) (hd : Consistent m d) :
    Preserves m d d := ⟨fun _ h => h, hd, fun _ => Iff.rfl⟩

theorem preserves_consistent (m : Model P W) {d s : List P} (h : Preserves m d s) :
    Consistent m s := by
  obtain ⟨w, hw⟩ := h.2.1
  exact ⟨w, compatible_of_subset m h.1 hw⟩

theorem preserves_trans (m : Model P W) {d s t : List P}
    (hds : Preserves m d s) (hst : Preserves m s t) : Preserves m d t :=
  ⟨fun p hp => hds.1 p (hst.1 p hp), hds.2.1,
    fun v => (hst.2.2 v).trans (hds.2.2 v)⟩

/-- Once a reduction is sufficient, adding original passages preserves sufficiency. -/
theorem preserves_between (m : Model P W) {d s t : List P}
    (h : Preserves m d s) (hst : ∀ p ∈ s, p ∈ t) (htd : ∀ p ∈ t, p ∈ d) :
    Preserves m d t := by
  refine ⟨htd, h.2.1, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    exact (h.2.2 v).mp (possible_of_subset m hst hv)
  · exact possible_of_subset m htd

theorem inconsistent_rejected [DecidableEq P] (m : Model P W) (d s : List P)
    (h : ¬ Consistent m d) : check m d s = false := by
  cases hc : check m d s with
  | false => rfl
  | true => exact False.elim (h ((check_correct m d s).mp hc).2.1)

/-- A certified reduction preserves singleton verdicts, not just acceptance. -/
theorem preserves_unique (m : Model P W) {d s : List P} (h : Preserves m d s)
    (v : Verdict) :
    (∀ u, Possible m s u ↔ u = v) ↔ (∀ u, Possible m d u ↔ u = v) := by
  constructor
  · intro hs u
    exact (h.2.2 u).symm.trans (hs u)
  · intro hd u
    exact (h.2.2 u).trans (hd u)

/-- Enumerate every subsequence, including empty and the full document. -/
def selections : List P → List (List P)
  | [] => [[]]
  | p :: ps => selections ps ++ (selections ps).map (p :: ·)

theorem mem_selections {d s : List P} : s ∈ selections d ↔ s.Sublist d := by
  induction d generalizing s with
  | nil => simp [selections]
  | cons p ps ih =>
    simp only [selections, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, rfl, ht⟩
    · rintro (h | ⟨t, rfl, ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, rfl⟩

def price (m : Model P W) (s : List P) : Nat := (s.map m.cost).sum

def cheapest {A : Type} (cost : A → Nat) : List A → Option A
  | [] => none
  | x :: xs => match cheapest cost xs with
    | none => some x
    | some y => if cost x ≤ cost y then some x else some y

theorem cheapest_none_iff {A : Type} (cost : A → Nat) (xs : List A) :
    cheapest cost xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [cheapest]
  | cons x xs =>
    cases hc : cheapest cost xs with
    | none => simp [cheapest, hc]
    | some y =>
      by_cases h : cost x ≤ cost y <;> simp [cheapest, hc, h]

theorem cheapest_spec {A : Type} (cost : A → Nat) (xs : List A) {x : A}
    (h : cheapest cost xs = some x) : x ∈ xs ∧ ∀ y ∈ xs, cost x ≤ cost y := by
  induction xs generalizing x with
  | nil => simp [cheapest] at h
  | cons a xs ih =>
    cases hc : cheapest cost xs with
    | none =>
      have hx : xs = [] := (cheapest_none_iff cost xs).mp hc
      subst xs
      simp [cheapest] at h
      subst x
      simp
    | some b =>
      have hb := ih hc
      by_cases hab : cost a ≤ cost b
      · simp [cheapest, hc, hab] at h
        subst x
        refine ⟨by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hab (hb.2 y hy)
      · simp [cheapest, hc, hab] at h
        subst x
        refine ⟨List.mem_cons_of_mem a hb.1, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hb.2 y hy

def minimize [DecidableEq P] (m : Model P W) (d : List P) : Option (List P) :=
  cheapest (price m) ((selections d).filter (check m d))

/-- The returned executable result is preserving and globally cheapest among
all source-order subsets. No greedy or probabilistic approximation is used. -/
theorem minimize_sound_optimal [DecidableEq P] (m : Model P W) (d s : List P)
    (h : minimize m d = some s) :
    s.Sublist d ∧ Preserves m d s ∧
      ∀ t, t.Sublist d → Preserves m d t → price m s ≤ price m t := by
  have hs := cheapest_spec (price m) ((selections d).filter (check m d)) h
  obtain ⟨hmem, hcheck⟩ := List.mem_filter.mp hs.1
  refine ⟨mem_selections.mp hmem, (check_correct m d s).mp hcheck, ?_⟩
  intro t ht hp
  exact hs.2 t (List.mem_filter.mpr ⟨mem_selections.mpr ht, (check_correct m d t).mpr hp⟩)

/-- The full document is a feasible candidate exactly when the model is consistent. -/
theorem minimize_none_iff [DecidableEq P] (m : Model P W) (d : List P) :
    minimize m d = none ↔ ¬ Consistent m d := by
  constructor
  · intro hn hd
    have hempty := (cheapest_none_iff (price m) ((selections d).filter (check m d))).mp hn
    have hmem : d ∈ (selections d).filter (check m d) :=
      List.mem_filter.mpr ⟨mem_selections.mpr (List.Sublist.refl d),
        (check_correct m d d).mpr (preserves_refl m d hd)⟩
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  · intro hd
    cases hm : minimize m d with
    | none => rfl
    | some s => exact False.elim (hd (minimize_sound_optimal m d s hm).2.1.2.1)

end Thinker.EvidenceReduction
