"""Generate closed Lean obligations and invoke the pinned probability bridge.

Only numeric literals enter generated Lean. A saved receipt is provenance, not
a substitute for replay; the engine retains the actual subprocess outcome.
"""
import importlib.util
import json
from pathlib import Path

from .probability_bridge import analyze, validate_chain, projection_check, posterior_budget_view
from .research import require
from .paper_analysis import sha
from .observation_semantics import ObservationSource, vector, rational, boolean

ROOT = Path(__file__).resolve().parents[1]
BRIDGE = ROOT/'thinker-lean/probability'


def verifier():
    spec = importlib.util.spec_from_file_location('thinker_probability_verifier', BRIDGE/'verify.py')
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def lean_source(exported):
    source=ObservationSource(exported)
    lines=['import ThinkerProbability', 'import Examples', 'import ObservationSemantics', 'set_option autoImplicit false',
           'set_option maxRecDepth 4096', 'set_option maxHeartbeats 2000000',
           'open MeasureTheory', 'open scoped ENNReal', 'namespace ThinkerProbability.Generated']
    lines += source.source_lines()
    for index,(model_name,chain) in enumerate(exported['chains'].items()):
        validate_chain(chain); n=len(chain['states']); tag=f'C{index}'
        lines += [f'def {tag}_K : Fin {n} → Fin {n} → ℚ := '+vector([vector([rational(x) for x in row]) for row in chain['transition']])]
        lines += source.chain_lines(model_name,index)
        labels=posterior_budget_view(chain); view_labels=sorted(set(labels))
        projection=projection_check(chain,labels)
        witness=next((f['states'] for f in projection['failures'] if f['kind']=='policy_factor'),None)
        if witness:
            actions=[json.dumps(s['continuation'],sort_keys=True) for s in chain['states']]
            action_labels=sorted(set(actions));s,t=witness
            lines += [f'def {tag}_view : Fin {n} → Nat := '+vector([str(view_labels.index(x)) for x in labels]),
                f'def {tag}_continuation : Fin {n} → Nat := '+vector([str(action_labels.index(x)) for x in actions]),
                f'theorem {tag}_view_insufficient : ¬ ∃ ρ : Nat → Nat, ∀ s, {tag}_continuation s = ρ ({tag}_view s) := by',
                f'  exact ThinkerProbability.different_actions_prevent_factorization {tag}_view {tag}_continuation {s} {t} (by decide) (by decide)']
        for goal in ('finished','resolved'):
            name=f'{tag}_{goal}'; result=analyze(chain,goal)
            lines += [f'def {name} : FiniteDrift.Model (Fin {n}) :=',
                f'  ⟨{tag}_K, '+vector([boolean(x) for x in chain[goal]])+'⟩',
                f'theorem {name}_stochastic : FinitePotential.Stochastic {name} := by unfold FinitePotential.Stochastic; decide +kernel',
                f'theorem {name}_tail : FinitePotential.survival {name} 2 {chain["start"]} = {rational(result["initial_survival"])} := by decide +kernel']
            if goal=='resolved':
                lines += [f'theorem {name}_meaning : ∀ s : Fin {n}, {name}.good s = true ↔',
                    f'  ThinkerProbability.Determined ({tag}_possible s) {tag}_answers := by',
                    '  unfold ThinkerProbability.Determined', '  decide +kernel',
                    f'theorem {name}_source_meaning : ∀ s, {name}.good s = true ↔',
                    f'  ThinkerProbability.Determined (possible sourceAllowed ({tag}_history s)) sourceAnswers := by',
                    f'  intro s; rw [{name}_meaning]',
                    f'  have h := funext ({tag}_logical_meaning s)',
                    '  rw [h]; rfl']
            else:
                lines += [f'theorem {name}_source_meaning : ∀ s, {name}.good s = finished sourcePlan ({tag}_history s) := by decide +kernel']
            f=result['finite_mean']
            if f is not None:
                lines += [f'def {name}_f : Fin {n} → ℚ := '+vector([rational(x) for x in f]),
                    f'theorem {name}_certificate : ThinkerProbability.MeanCertificate {name} {name}_f := by decide +kernel',
                    f'theorem {name}_mean {{Ω : Type*}} [MeasurableSpace Ω]',
                    '  (μ : Measure Ω) [IsProbabilityMeasure μ] (history : Filtration ℕ ‹MeasurableSpace Ω›)',
                    f'  (X : ℕ → Ω → Fin {n}) (hX : FiniteDrift.Realization {name} μ history X)',
                    f'  (hi : ∀ ω, X 0 ω = {chain["start"]}) :',
                    f'  FiniteDrift.expectedHitCount {name} μ X = ENNReal.ofReal ({rational(result["expected_steps"])} : ℝ) := by',
                    f'  exact ThinkerProbability.mean_certificate_sound {name} {name}_f {name}_certificate μ history X hX {chain["start"]} hi']
            if any(result['closed_bad']):
                lines += [f'def {name}_U : Fin {n} → Bool := '+vector([boolean(x) for x in result['closed_bad']]),
                    f'theorem {name}_obstruction : FinitePotential.checkClosedBad {name} {name}_U = true := by decide +kernel']
                if result['initial_in_closed_bad']:
                    lines += [f'theorem {name}_never {{Ω : Type*}} [MeasurableSpace Ω]',
                        '  (μ : Measure Ω) [IsProbabilityMeasure μ] (history : Filtration ℕ ‹MeasurableSpace Ω›)',
                        f'  (X : ℕ → Ω → Fin {n}) (hX : FiniteDrift.Realization {name} μ history X)',
                        f'  (hi : ∀ ω, X 0 ω = {chain["start"]}) : FiniteDrift.expectedHitCount {name} μ X = ⊤ := by',
                        f'  exact ThinkerProbability.obstruction_sound {name} {name}_stochastic {name}_U {name}_obstruction μ history X hX {chain["start"]} (by decide) hi']
    lines += ['end ThinkerProbability.Generated']
    # Reuse the all-declarations audit, including generated theorem dependencies.
    audit=(BRIDGE/'Audit.lean').read_text()
    lines += ['\n'.join(line for line in audit.splitlines() if not line.startswith('import '))]
    return '\n'.join(lines)+'\n'


def replay(exported, folder):
    folder=Path(folder);folder.mkdir(parents=True,exist_ok=True)
    v=verifier(); report_path=BRIDGE/'.build/verified/verification.json'
    require(report_path.is_file(),'Build the bridge first: python3 thinker-lean/probability/verify.py')
    report=json.loads(report_path.read_text());require(report['status']=='PASS','Bridge audit failed')
    require(report['ppgraph_revision']==v.PIN,'Bridge revision changed; rebuild')
    for name,h in report['input_sha256'].items():require(sha(BRIDGE/name)==h,'Bridge source changed; rebuild')
    require(sha(BRIDGE/'.build/ThinkerProbability.olean')==report['olean_sha256'],'Bridge object changed; rebuild')
    for name,h in report['objects_sha256'].items():require(sha(BRIDGE/'.build'/name)==h,'Bridge object changed; rebuild')
    source=folder/'Certificate.lean'; source.write_text(lean_source(exported))
    output=v.run_lean(source);log=folder/'lean.log';log.write_text(output)
    records=[s.removeprefix('THINKER_PROBABILITY_AUDIT ') for s in output.splitlines() if s.startswith('THINKER_PROBABILITY_AUDIT ')]
    require(len(records)==1,'Missing Lean audit result')
    audit=json.loads(records[0]);require(audit['status']=='PASS','Generated theorem audit failed')
    generated=[r for r in audit['entries'] if r['name'].startswith('ThinkerProbability.Generated.')]
    require(bool(generated),'No generated theorems checked')
    receipt=dict(status='PASS',source_sha256=sha(source),log_sha256=sha(log),
        bridge_audit_sha256=sha(report_path),ppgraph_revision=v.PIN,generated_theorems=generated,
        translation_validation=dict(version=1,input_sha256=exported['input_sha256'],
            labels=ObservationSource(exported).labels(),
            checked=['transition kernel','positive-history coverage and unique representation',
                     'posterior and model retention','logical support and target predicate',
                     'policy decisions and terminal predicate','cost and remaining budget']),
        scope='Fresh Lean kernel check with per-export translation validation against independently defined observation semantics. Primitive JSON-to-Lean encoding, declared probabilities, conditional independence, logical exclusions and physical interpretation remain assumptions/review obligations; no universal compiler correctness theorem.')
    (folder/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt
