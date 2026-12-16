import ThinkerLean.CataloguePolicy

namespace Thinker.MethodContractExamples
open MethodContract

def source : Fact String := ⟨"input", "Declared input binding", true, ["source-receipt"], []⟩
def target : Fact String := ⟨"feasible", "A valid finite schedule exists", false, [], []⟩
def before : Snapshot String := ⟨"finite-scheduling-v1", [source, target]⟩
def method : Method String := ⟨"search", [⟨"input", true⟩], ["feasible"], [], .check, 2,
  [.progress, .negative, .inconclusive, .failure]⟩
def positive : Snapshot String := { before with facts := [source, { target with positive := ["schedule"] }] }
def leaked : Snapshot String := { before with facts := [{ source with meaning := "A different input" }, target] }
def fresh : Fact String := ⟨"new-question", "An unproved alternative", false, [], []⟩
def expanded : Snapshot String := { before with facts := before.facts ++ [fresh] }

theorem unknown_does_not_answer : CataloguePolicy.known before ⟨"feasible", true⟩ = false := by decide
theorem missing_method_is_unresolved :
    CataloguePolicy.decideNext before [[⟨"feasible",true⟩]] [method]
      (fun _ => false) (fun _ => false) true false = .unresolved := by
  simp [CataloguePolicy.decideNext, before, source, target, CataloguePolicy.known,
    ResearchKernel.complete, CataloguePolicy.rank, CataloguePolicy.choose,
    CataloguePolicy.eligible, ResearchKernel.eligible, method]
theorem inconclusive_with_claim_is_rejected : checkResult method before positive .inconclusive = false := by decide
theorem protected_meaning_change_is_rejected : checkResult method before leaked .progress = false := by decide
theorem expansion_must_start_open :
    checkResult { method with kind := .expand } before
      { before with facts := before.facts ++ [{ fresh with positive := ["invented"] }] } .progress = false := by decide

def checks : List (String × Bool) := [
  ("catalogue accepts a declared positive effect", checkResult method before positive .progress),
  ("catalogue rejects an inconclusive asserted answer", !checkResult method before positive .inconclusive),
  ("catalogue protects old meanings", !checkResult method before leaked .progress),
  ("catalogue keeps failure free of scientific effects", checkResult method before before .failure),
  ("catalogue only expands with permission", !checkResult method before expanded .progress),
  ("catalogue permits new open questions", checkResult { method with kind := .expand } before expanded .progress),
  ("catalogue sees unsupported target as open", !(CataloguePolicy.known before ⟨"feasible",true⟩)),
  ("catalogue rejects loss of old evidence", !checkResult method before
    { before with facts := [{ source with positive := [] }, target] } .progress)]

end Thinker.MethodContractExamples
