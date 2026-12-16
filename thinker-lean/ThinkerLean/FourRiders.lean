import ThinkerLean.CataloguePolicy

/-! Executable Four Riders for a declared finite research catalogue.

These algorithms inspect typed questions, prerequisites, competing methods and
actual evidence changes. They do not infer the meaning of prose. In particular,
the named scheduling policy is not a universal measure of scientific interest.
Evidence presence has semantic force only with a sound domain backend.
-/
namespace Thinker.FourRiders
open MethodContract
abbrev Literal := ResearchKernel.Literal String

inductive Verdict where
  | admit | revise
  deriving Repr, DecidableEq

structure Check where
  obligation : String
  passed : Bool
  deriving Repr, DecidableEq

def passes (checks : List Check) : Bool := checks.all (·.passed)
def verdict (checks : List Check) : Verdict := if passes checks then .admit else .revise
def outstanding (checks : List Check) : List String :=
  (checks.filter (fun c => !c.passed)).map (·.obligation)

theorem passes_iff (checks : List Check) :
    passes checks = true ↔ ∀ c ∈ checks, c.passed = true := List.all_eq_true

theorem admitted_checks (checks : List Check) (h : verdict checks = .admit) :
    ∀ c ∈ checks, c.passed = true := by
  unfold verdict at h
  split at h
  next yes => exact (passes_iff checks).mp yes
  next _ => contradiction

theorem outstanding_iff (checks : List Check) (name : String) :
    name ∈ outstanding checks ↔ ∃ c ∈ checks, c.obligation = name ∧ c.passed = false := by
  simp only [outstanding, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨hc, hp⟩, hn⟩; exact ⟨c, hc, hn, by simpa using hp⟩
  · rintro ⟨c, hc, hn, hp⟩; exact ⟨c, ⟨hc, by simpa using hp⟩, hn⟩

/-- A restricted answer contract: alternatives of jointly required literals.
Shared subquestions keep their fact IDs. A route is not an informal explanation.
-/
structure Question where
  id : String
  meaning : String
  purpose : String
  scope : String
  subquestions : List String
  answerRoutes : List (List Literal)

def textPresent (s : String) : Bool := !s.trimAscii.toString.isEmpty
def defined (s : Snapshot String) (id : String) : Bool :=
  s.facts.any fun f => f.id == id && textPresent f.meaning
def conflict (f : Fact String) : Bool := !f.positive.isEmpty && !f.negative.isEmpty
def unique (s : Snapshot String) : Bool := decide (s.facts.map (·.id)).Nodup
def routeValid (s : Snapshot String) (route : List Literal) : Bool :=
  !route.isEmpty && route.all (fun l => defined s l.fact &&
    !(s.facts.any fun f => f.id == l.fact && f.control) &&
    !(route.any fun r => r.fact == l.fact && r.positive != l.positive))

structure QuestionReport where
  question : Question
  checks : List Check
  remaining : List String
  completed : Bool

def inspectQuestion (q : Question) (s : Snapshot String) : QuestionReport :=
  ⟨q,
   [⟨"question identity, meaning and purpose", [q.id,q.meaning,q.purpose,q.scope].all textPresent⟩,
    ⟨"question scope matches current state", q.scope == s.scope⟩,
    ⟨"unambiguous fact identities", unique s⟩,
    ⟨"subquestions have definitions", q.subquestions.all (defined s)⟩,
    ⟨"nonvacuous and bound answer routes", !q.answerRoutes.isEmpty &&
      q.answerRoutes.all (routeValid s)⟩],
   CataloguePolicy.roots s q.answerRoutes,
   ResearchKernel.complete (CataloguePolicy.known s) q.answerRoutes⟩

structure AssumptionReport where
  scope : String
  declared : List String
  required : List Literal
  missing : List Literal
  conflicts : List String
  checks : List Check

def inspectAssumptions (q : Question) (s : Snapshot String) (declared : List String)
    (m : Method String) : AssumptionReport :=
  ⟨s.scope, declared, m.requires,
   m.requires.filter (fun l => !(CataloguePolicy.known s l)),
   (s.facts.filter conflict).map (·.id),
   [⟨"assumption scope matches question", s.scope == q.scope⟩,
    ⟨"declared assumption texts are explicit", declared.all textPresent⟩,
    ⟨"required premises have unopposed support", m.requires.all (CataloguePolicy.known s)⟩,
    ⟨"no contradictory evidence", !(s.facts.any conflict)⟩]⟩

theorem missing_iff (q : Question) (s : Snapshot String) (ds : List String)
    (m : Method String) (l : Literal) :
    l ∈ (inspectAssumptions q s ds m).missing ↔
      l ∈ m.requires ∧ CataloguePolicy.known s l = false := by
  simp [inspectAssumptions]

theorem assumptions_require_support (q : Question) (s : Snapshot String)
    (ds : List String) (m : Method String)
    (h : passes (inspectAssumptions q s ds m).checks = true) :
    ∀ l ∈ m.requires, CataloguePolicy.known s l = true := by
  have all := (passes_iff _).mp h
  have hp := all ⟨"required premises have unopposed support", m.requires.all (CataloguePolicy.known s)⟩
    (by simp [inspectAssumptions])
  exact List.all_eq_true.mp hp

theorem unsupported_assumption_rejected (q : Question) (s : Snapshot String)
    (ds : List String) (m : Method String) (l : Literal)
    (member : l ∈ m.requires) (missing : CataloguePolicy.known s l = false) :
    passes (inspectAssumptions q s ds m).checks = false := by
  cases h : passes (inspectAssumptions q s ds m).checks
  · rfl
  · have yes := assumptions_require_support q s ds m h l member
    simp [missing] at yes

/-- Explicit scheduling policy; its cost is not a probability or truth score. -/
inductive SelectionPolicy where
  | dependencyKindCostId
  deriving Repr, DecidableEq

structure Alternative where
  method : String
  kind : Kind
  cost : Nat
  expectedTargets : List String
  missing : List Literal
  available : Bool
  attempted : Bool
  relevant : Bool
  eligible : Bool

def inspectAlternative (s : Snapshot String) (needed : List String)
    (attempted available : String → Bool) (m : Method String) : Alternative :=
  ⟨m.id, m.kind, m.cost,
   ((m.writes ++ m.contributes).filter (fun x => needed.contains x)).eraseDups,
   m.requires.filter (fun l => !(CataloguePolicy.known s l)),
   available m.id, attempted m.id, CataloguePolicy.touches m needed,
   CataloguePolicy.eligible s needed attempted available m⟩

structure InsightPlan where
  policy : SelectionPolicy
  alternatives : List Alternative
  recommended : Option String
  selected : String
  checks : List Check

def inspectInsight (s : Snapshot String) (needed : List String)
    (attempted available : String → Bool) (methods : List (Method String))
    (selected : Method String) : InsightPlan :=
  let ordered := CataloguePolicy.rank methods
  let recommended := (CataloguePolicy.choose s needed attempted available ordered).map (·.id)
  ⟨.dependencyKindCostId,
   ordered.map (inspectAlternative s needed attempted available), recommended, selected.id,
   [⟨"unambiguous method identities", decide (methods.map (·.id)).Nodup⟩,
    ⟨"selected method is eligible", CataloguePolicy.eligible s needed attempted available selected⟩,
    ⟨"selected method follows the declared policy", recommended == some selected.id⟩]⟩

theorem insight_requires_eligibility (s : Snapshot String) (needed : List String)
    (attempted available : String → Bool) (methods : List (Method String)) (m : Method String)
    (h : passes (inspectInsight s needed attempted available methods m).checks = true) :
    CataloguePolicy.eligible s needed attempted available m = true := by
  exact (passes_iff _).mp h
    ⟨"selected method is eligible", CataloguePolicy.eligible s needed attempted available m⟩
    (by simp [inspectInsight])

theorem insight_follows_policy (s : Snapshot String) (needed : List String)
    (attempted available : String → Bool) (methods : List (Method String)) (m : Method String)
    (h : passes (inspectInsight s needed attempted available methods m).checks = true) :
    (CataloguePolicy.choose s needed attempted available (CataloguePolicy.rank methods)).map (·.id) =
      some m.id := by
  have all := (passes_iff _).mp h
  have hp := all
    ⟨"selected method follows the declared policy",
     (CataloguePolicy.choose s needed attempted available (CataloguePolicy.rank methods)).map (·.id) == some m.id⟩
    (by simp [inspectInsight])
  exact beq_iff_eq.mp hp

structure EvidencePlan where
  writes : List String
  allowedOutcomes : List Outcome
  checks : List Check

def inspectEvidencePlan (s : Snapshot String) (m : Method String) : EvidencePlan :=
  ⟨m.writes, m.outcomes,
   [⟨"method identity", textPresent m.id⟩,
    ⟨"declared possible outcomes", !m.outcomes.isEmpty⟩,
    ⟨"declared and bound effects", !(m.writes ++ m.contributes).isEmpty &&
      (m.writes ++ m.contributes).all (defined s)⟩]⟩

structure Before where
  question : QuestionReport
  assumptions : AssumptionReport
  insight : InsightPlan
  justification : EvidencePlan

def Before.checks (b : Before) : List Check :=
  b.question.checks ++ b.assumptions.checks ++ b.insight.checks ++ b.justification.checks
def Before.admitted (b : Before) : Bool := passes b.checks

def reviewBefore (q : Question) (s : Snapshot String) (ds needed : List String)
    (attempted available : String → Bool) (methods : List (Method String)) (m : Method String) : Before :=
  ⟨inspectQuestion q s, inspectAssumptions q s ds m,
   inspectInsight s needed attempted available methods m, inspectEvidencePlan s m⟩

theorem before_all_riders (b : Before) (h : b.admitted = true) :
    passes b.question.checks = true ∧ passes b.assumptions.checks = true ∧
    passes b.insight.checks = true ∧ passes b.justification.checks = true := by
  simpa [Before.admitted, Before.checks, passes, List.all_append, Bool.and_eq_true,
    and_assoc] using h

theorem before_requires_supported_premises (q : Question) (s : Snapshot String)
    (ds needed : List String) (attempted available : String → Bool)
    (methods : List (Method String)) (m : Method String)
    (h : (reviewBefore q s ds needed attempted available methods m).admitted = true) :
    ∀ l ∈ m.requires, CataloguePolicy.known s l = true :=
  assumptions_require_support q s ds m (before_all_riders _ h).2.1

theorem before_follows_policy (q : Question) (s : Snapshot String)
    (ds needed : List String) (attempted available : String → Bool)
    (methods : List (Method String)) (m : Method String)
    (h : (reviewBefore q s ds needed attempted available methods m).admitted = true) :
    (CataloguePolicy.choose s needed attempted available (CataloguePolicy.rank methods)).map (·.id) =
      some m.id :=
  insight_follows_policy s needed attempted available methods m (before_all_riders _ h).2.2.1

/-- Recorded support, never an automatic claim of a kernel-checked theorem. -/
inductive EvidenceStatus where
  | open | supported | refuted | conflict
  deriving Repr, DecidableEq

def status (f : Fact String) : EvidenceStatus :=
  if f.positive.isEmpty then (if f.negative.isEmpty then .open else .refuted)
  else if f.negative.isEmpty then .supported else .conflict

structure EvidenceChange where
  fact : String
  before : EvidenceStatus
  after : EvidenceStatus
  addedPositive : List String
  addedNegative : List String

def changes (s t : Snapshot String) : List EvidenceChange :=
  t.facts.filterMap fun g =>
    match s.facts.find? (·.id == g.id) with
    | none => none
    | some f =>
      let pos := g.positive.filter (fun e => !f.positive.contains e)
      let neg := g.negative.filter (fun e => !f.negative.contains e)
      if pos.isEmpty && neg.isEmpty then none
      else some ⟨g.id, status f, status g, pos, neg⟩

structure InsightResult where
  expectedTargets : List String
  observedChanges : List EvidenceChange
  openedQuestions : List String
  remaining : List String

def openedQuestions (s t : Snapshot String) : List String :=
  (t.facts.filter (fun g => !(s.facts.any (·.id == g.id)))).map (·.id)

structure EvidenceResult where
  outcome : Outcome
  changes : List EvidenceChange
  checks : List Check

def inspectEvidenceResult (m : Method String) (s t : Snapshot String) (o : Outcome) : EvidenceResult :=
  let delta := changes s t
  ⟨o, delta,
   [⟨"method result satisfies its effect contract", checkResult m s t o⟩,
    ⟨"result identities remain unambiguous", unique t⟩,
    ⟨"result has no contradictory support", !(t.facts.any conflict)⟩,
    ⟨"reported progress has new evidence or open questions", match o with
      | .progress => delta.any (fun c => !c.addedPositive.isEmpty) || !(openedQuestions s t).isEmpty
      | _ => true⟩,
    ⟨"reported negative result has new negative evidence", match o with
      | .negative => delta.any (fun c => !c.addedNegative.isEmpty)
      | _ => true⟩]⟩

structure After where
  question : QuestionReport
  assumptions : AssumptionReport
  insight : InsightResult
  justification : EvidenceResult

def After.checks (a : After) : List Check :=
  a.question.checks ++ a.assumptions.checks ++ a.justification.checks
def After.admitted (a : After) : Bool := passes a.checks

def reviewAfter (q : Question) (ds needed : List String) (m : Method String)
    (s t : Snapshot String) (o : Outcome) : After :=
  ⟨inspectQuestion q t, inspectAssumptions q t ds m,
   ⟨((m.writes ++ m.contributes).filter (fun x => needed.contains x)).eraseDups,
    changes s t, openedQuestions s t,
    CataloguePolicy.roots t q.answerRoutes⟩,
   inspectEvidenceResult m s t o⟩

theorem after_effects_valid (q : Question) (ds needed : List String) (m : Method String)
    (s t : Snapshot String) (o : Outcome)
    (h : (reviewAfter q ds needed m s t o).admitted = true) : ValidResult m s t o := by
  have all := (passes_iff _).mp h
  have hc := all ⟨"method result satisfies its effect contract", checkResult m s t o⟩
    (by simp [After.checks, reviewAfter, inspectEvidenceResult])
  exact checker_sound m s t o hc

theorem after_retains_evidence (q : Question) (ds needed : List String) (m : Method String)
    (s t : Snapshot String) (o : Outcome)
    (h : (reviewAfter q ds needed m s t o).admitted = true) : RetainsSnapshot s t :=
  accepted_retains_facts_and_evidence m s t o (after_effects_valid q ds needed m s t o h)

theorem empty_progress_is_rejected (q : Question) (ds needed : List String)
    (m : Method String) (s t : Snapshot String)
    (noChanges : changes s t = []) (noQuestions : openedQuestions s t = []) :
    (reviewAfter q ds needed m s t .progress).admitted = false := by
  cases h : (reviewAfter q ds needed m s t .progress).admitted
  · rfl
  · have all := (passes_iff _).mp h
    have hc := all
      ⟨"reported progress has new evidence or open questions",
       (changes s t).any (fun c => !c.addedPositive.isEmpty) || !(openedQuestions s t).isEmpty⟩
      (by simp [After.checks, reviewAfter, inspectEvidenceResult])
    simp [noChanges, noQuestions] at hc

theorem unresolved_does_not_create_answers (q : Question) (ds needed : List String)
    (m : Method String) (s t : Snapshot String) (o : Outcome)
    (h : (reviewAfter q ds needed m s t o).admitted = true) (hu : Unresolved o) :
    (∀ f ∈ s.facts, f ∈ t.facts) ∧ (∀ g ∈ t.facts, g ∈ s.facts) :=
  unresolved_cannot_assert_facts m s t o (after_effects_valid q ds needed m s t o h) hu

theorem question_completed_has_whole_route (q : Question) (s : Snapshot String)
    (h : (inspectQuestion q s).completed = true) :
    ∃ route ∈ q.answerRoutes, route ≠ [] ∧ ∀ l ∈ route, CataloguePolicy.known s l = true :=
  ResearchKernel.completion_uses_one_whole_route _ _ h

end Thinker.FourRiders
