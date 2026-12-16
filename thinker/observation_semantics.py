"""Serialize primitive inputs and exported states for independent Lean validation.

This module does not call the policy compiler, posterior updater or matrix
analyzer. It emits closed equalities against ObservationSemantics.lean. Label
encoding is reviewed/tested Python; this is per-export translation validation,
not a universal proof of this serializer or of physical observation laws.
"""
from fractions import Fraction as F

from .research import digest, require


def vector(values): return '![' + ', '.join(values) + ']'
def rational(value):
    value = F(value)
    return f'({value.numerator} / {value.denominator} : ℚ)'
def boolean(value): return 'true' if value else 'false'


class ObservationSource:
    def __init__(self, exported):
        require(exported.get('version') == 2 and 'source_problem' in exported,
                'Translation validation requires a version-2 export with source_problem')
        self.exported = exported
        self.p = exported['source_problem']
        self.target = exported['target']
        require(exported['input_sha256'] == digest(dict(problem=self.p,
                policy=exported['policy'], target=self.target)), 'Changed source identity')
        self.worlds = list(self.p['worlds'])
        self.experiments = {q['id']: q for q in self.p['experiments']}
        self.actions = list(self.experiments)
        self.outcomes = sorted({z for q in self.experiments.values() for z in q['outcomes']})
        self.models = {m['id']: m for m in self.p['models']}
        require(set(exported['chains']) == set(self.models), 'Missing or extra model chain')
        self.answers = list(self.p['answers'])
        self.target_labels = sorted(set(self.target['answer_by_world'].values()))
        self.pairs = [(m, w) for m in self.models for w in self.worlds]

    def labels(self):
        return dict(worlds=self.worlds, actions=self.actions, outcomes=self.outcomes,
                    recommendations=self.answers, target_answers=self.target_labels,
                    logical_pairs=[list(p) for p in self.pairs], models=list(self.models))

    def plan(self, node):
        if node['kind'] == 'answer':
            return f'(.answer {self.answers.index(node["answer"])})'
        require(node['kind'] == 'observe', 'Invalid policy node')
        branches = ', '.join(f'({self.outcomes.index(z)}, {self.plan(child)})'
                             for z, child in node['branches'].items())
        return f'(.observe {self.actions.index(node["experiment"])} [{branches}])'

    def history(self, history):
        return '[' + ', '.join(f'({self.actions.index(h["experiment"])}, '
                              f'{self.outcomes.index(h["outcome"])})' for h in history) + ']'

    def source_lines(self):
        nw, na, nz, np = len(self.worlds), len(self.actions), len(self.outcomes), len(self.pairs)
        lines = ['open ThinkerProbability.Observation',
                 f'def sourcePlan : Plan := {self.plan(self.exported["policy"])}',
                 f'def sourceOutcomes : Finset Nat := Finset.range {nz}',
                 'def sourceCost : Nat → ℚ',
                 *[f'  | {a} => {rational(self.experiments[q]["cost"])}' for a, q in enumerate(self.actions)],
                 '  | _ => 0',
                 f'def sourceAnswers : Fin {np} → Nat := ' + vector([
                     str(self.target_labels.index(self.target['answer_by_world'][w])) for _, w in self.pairs]),
                 f'def sourceAllowed (a : Nat) (w : Fin {np}) (z : Nat) : Bool :=',
                 '  match a, z with']
        for a, q in enumerate(self.actions):
            for z, label in enumerate(self.outcomes):
                vals = [boolean(label in self.target['possible'][m][q][w]) for m, w in self.pairs]
                lines.append(f'  | {a}, {z} => {vector(vals)} w')
        lines.append('  | _, _ => false')
        for mi, (m, model) in enumerate(self.models.items()):
            name = f'sourceE{mi}'
            lines += [f'def {name} : Experiment (Fin {nw}) :=',
                      '  ⟨' + vector([rational(model['prior'][w]) for w in self.worlds]) + ',',
                      '   fun a w z => match a, z with']
            for a, q in enumerate(self.actions):
                for z, label in enumerate(self.outcomes):
                    vals = [rational(model['likelihood'][q][w].get(label, 0)) for w in self.worlds]
                    lines.append(f'   | {a}, {z} => {vector(vals)} w')
            lines += ['   | _, _ => 0⟩',
                      f'theorem {name}_valid :',
                      f'  (∀ w, 0 ≤ {name}.prior w) ∧ (∑ w, {name}.prior w) = 1 ∧',
                      f'  (∀ a : Fin {na}, ∀ w, (∑ z ∈ sourceOutcomes, {name}.likelihood a w z) = 1) ∧',
                      f'  (∀ a : Fin {na}, ∀ w, ∀ z : Fin {nz}, 0 ≤ {name}.likelihood a w z) ∧',
                      f'  (∀ a : Fin {na}, ∀ w : Fin {nw}, ∀ z : Fin {nz},',
                      f'    0 < {name}.likelihood a w z → sourceAllowed a ⟨{mi*nw} + w.val, by omega⟩ z = true) := by',
                      '  decide +kernel']
        return lines

    def chain_lines(self, model_name, index):
        chain = self.exported['chains'][model_name]
        require(chain['model'] == model_name, 'Chain/model identity mismatch')
        states = chain['states']; n = len(states); tag = f'C{index}'
        mi = list(self.models).index(model_name); e = f'sourceE{mi}'
        nw, np = len(self.worlds), len(self.pairs)
        lines = [f'def {tag}_history : Fin {n} → History := ' + vector([self.history(s['history']) for s in states]),
                 f'theorem {tag}_translation : Translation {e} sourcePlan sourceOutcomes',
                 f'  {tag}_history {chain["start"]} {tag}_K := by',
                 '  constructor <;> decide +kernel',
                 f'theorem {tag}_coverage (h : History) (hr : Reachable {e} sourcePlan sourceOutcomes h) :',
                 f'  ∃! s, {tag}_history s = h :=',
                 f'  translation_unique_representative {e} sourcePlan sourceOutcomes {tag}_history {chain["start"]} {tag}_K {tag}_translation h hr']
        decisions = []
        for s in states:
            node = s['continuation']
            decisions.append(f'some (false, {self.answers.index(node["answer"])})' if node['kind'] == 'answer'
                             else f'some (true, {self.actions.index(node["experiment"])})')
            pairs = [tuple(p) for p in s['logical_candidates']]
            require(len(set(pairs)) == len(pairs) and set(pairs) <= set(self.pairs), 'Invalid logical candidates')
            retained = s['belief']['retained']
            require(set(retained) <= set(self.models) and set(s['belief']['excluded']) == set(self.models)-set(retained),
                    'Invalid retained/excluded model partition')
        lines += [f'def {tag}_decision : Fin {n} → Option (Bool × Nat) := ' + vector(decisions),
                  f'def {tag}_cost : Fin {n} → ℚ := ' + vector([rational(c) for c in chain['cost']]),
                  f'def {tag}_budget : Fin {n} → ℚ := ' + vector([rational(s['remaining_budget']) for s in states]),
                  f'theorem {tag}_operational_meaning : ∀ s,',
                  f'  {tag}_decision s = decision sourcePlan ({tag}_history s) ∧',
                  f'  {tag}_cost s = stepCost sourcePlan sourceCost ({tag}_history s) ∧',
                  f'  {tag}_budget s = remaining sourceCost {rational(self.p["budget"])} ({tag}_history s) ∧',
                  f'  0 ≤ {tag}_budget s := by decide +kernel',
                  f'def {tag}_answers := sourceAnswers',
                  f'def {tag}_possible : Fin {n} → Fin {np} → Bool := ' + vector([
                      vector([boolean(list(p) in s['logical_candidates']) for p in self.pairs]) for s in states]),
                  f'theorem {tag}_logical_meaning : ∀ s w, {tag}_possible s w = possible sourceAllowed ({tag}_history s) w := by decide +kernel']
        for mi, m in enumerate(self.models):
            name = f'{tag}_E{mi}'; e = f'sourceE{mi}'
            records = [s['belief']['retained'].get(m) for s in states]
            lines += [f'def {name}_mass : Fin {n} → ℚ := ' + vector([rational(r['history_probability'] if r else 0) for r in records]),
                      f'def {name}_posterior : Fin {n} → Fin {nw} → ℚ := ' + vector([
                          vector([rational(r['posterior'][w] if r else 0) for w in self.worlds]) for r in records]),
                      f'def {name}_retained : Fin {n} → Bool := ' + vector([boolean(r is not None) for r in records]),
                      f'theorem {name}_belief_meaning : ∀ s,',
                      f'  {name}_mass s = mass {e} ({tag}_history s) ∧',
                      f'  ({name}_retained s = true ↔ 0 < mass {e} ({tag}_history s)) ∧',
                      f'  ∀ w, {name}_posterior s w = posterior {e} ({tag}_history s) w := by decide +kernel']
        return lines
