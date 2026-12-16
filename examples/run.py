"""Run the published examples in separate, non-overwriting output directories."""
import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Only an explicit --fetch can download a recording. Each command also runs directly.
GROUPS = {
    'python': {
        'questions': 'question_information.replay',
        'sum': 'sum_view.replay',
        'atms': 'scripts/run_atms_support.py',
        'alsomitra': 'alsomitra_support.study',
        'evidence': 'paper_reading.evidence',
        'review': 'paper_reading.rejection',
        'cadence': 'eeg_review.cadence',
        'mobile': 'mobile_choice.study',
        'goals': 'goal_selection.study --goal select --property phi4',
        'planned': 'decision_mdp.study --policy planned',
        'myopic': 'decision_mdp.study --policy myopic',
        'mdp': 'decision_mdp.verify',
        'circuit': 'circuit_diagnosis.study',
        'sensors': 'circuit_diagnosis.extension',
        'joint': 'circuit_diagnosis.joint',
        'obligations': 'obligations.study',
        'growth': 'question_growth.study',
    },
    'lean': {
        'bytes': 'interface_repair.study',
        'bits': 'interface_repair.study --case second-obstruction',
        'selection': 'obstruction_selection.study',
        'shared': 'shared_research.study',
        'methods': 'method_contracts.study',
        'step': 'step_value.study',
        'sequence': 'sequence_value.study',
        'answers': 'answer_contracts.study',
    },
    'ppgraph': {
        'probability': 'probability_bridge.study',
        'transfer': 'probability_transfer.study',
    },
    'science': {
        'flow': 'markov_gradient_flow.study',
        'neurons': 'neuroscience.study',
    },
}
COMMANDS = {key: value for group in GROUPS.values() for key, value in group.items()}


def execute(name, directory, options):
    module, *flags = COMMANDS[name].split()
    command = [sys.executable, '-B']
    target = directory/name
    if name == 'atms':
        target = target.with_suffix('.json')
        command += [module, '--output', str(target)]
    else:
        if name == 'flow':
            target = target.with_suffix('.json')
        if name == 'neurons':
            if options.data:
                flags.extend(['--data', str(options.data.resolve())])
            if options.fetch:
                flags.append('--fetch')
            if options.proof:
                flags.append('--proof')
        command += ['-m', 'examples.'+module, *flags, '--out', str(target)]
    log = directory/(name+'.log')
    print('Running', name, flush=True)
    with log.open('x') as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode or not target.exists():
        print(log.read_text()[-1200:], file=sys.stderr)
        raise RuntimeError(f'{name} failed. See {log}')
    artifacts = [target/'RUNS.md', target/'GRAPH.txt', target/'PAPER_REPORT.md',
                 target/'verification.json', target/'summary.json', target/'ANALYSIS.json',
                 target.with_suffix('.json'), log]
    entry = next(p for p in artifacts if p.is_file())
    return entry.relative_to(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('example', choices=[*GROUPS, *COMMANDS], nargs='?')
    parser.add_argument('--out', type=Path, help='A new directory. Defaults to a fresh directory under runs/.')
    parser.add_argument('--data', type=Path, help='Path to the pinned two-cell MAT recording')
    parser.add_argument('--fetch', action='store_true', help='Fetch the public recording for neurons')
    parser.add_argument('--proof', action='store_true', help='Also prove the selected finite neural policies')
    options = parser.parse_args()
    if not options.example:
        for group, entries in GROUPS.items():
            print(group.ljust(12), ' '.join(entries))
        return
    if not __debug__:
        parser.error('Run without -O so the independent checks remain active.')
    names = list(GROUPS.get(options.example, {options.example: None}))
    if 'neurons' not in names and (options.data or options.fetch or options.proof):
        parser.error('Recording options only apply to neurons and science.')
    stamp = datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S-%f')
    out = (options.out or ROOT/'runs'/f'{options.example}-{stamp}').resolve()
    out.mkdir(parents=True, exist_ok=False)
    print('Output', out, flush=True)
    with (out/'README.md').open('x') as index:
        index.write('# Thinker examples\n\nA completed run can leave the research question open. Inspect the evidence and status below.\n\n')
        for name in names:
            entry = execute(name, out, options)
            index.write(f'- [{name}]({entry}) · [console]({name}.log)\n')
            index.flush()
    if 'planned' in names and 'myopic' in names:
        for name, expected in [('planned', [5]), ('myopic', [1, 5])]:
            report = json.loads((out/name/'summary.json').read_text())
            if report['final']['candidates'] != expected:
                raise ValueError('Unexpected two-action comparison')
            print(name, report['actions'], 'remaining candidates', expected)
    print('Completed', len(names), 'examples. Open', out/'README.md')


if __name__ == '__main__':
    main()
