#!/usr/bin/env python3
"""Audit the public Lean model. The private paper corpus and its checks are excluded."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / '.build/verified'


def run(args, log):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    (RESULTS / log).write_text(result.stdout + result.stderr, encoding='utf-8')
    if result.returncode:
        raise RuntimeError('Command failed: ' + ' '.join(args) + '; see ' + str(RESULTS / log))
    return result.stdout


def write_report(report):
    (RESULTS / 'verification.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    sources = sorted(list(ROOT.glob('*.lean')) + list((ROOT / 'ThinkerLean').glob('*.lean')))
    inputs = sources + [ROOT / name for name in
        ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'scripts/verify.py', 'scripts/check_cycle.py',
         'scripts/check_research.py', 'scripts/check_repair.py')]
    inputs += sorted((ROOT / 'execution_cycle/fixtures').glob('*.json'))
    inputs += sorted((ROOT / 'native_research/fixtures').glob('*.json'))
    report = dict(status='RUNNING', timestamp_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        scope='Lean question model and native cycle, executable/differential checks and axiom dependencies; no universal Python refinement or IO proof.',
        input_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs})
    write_report(report)
    try:
        run(['lake', 'build'], 'build.log')
        print('PASS: library and executable build', flush=True)
        report['lean_version'] = run(['lake', 'env', 'lean', '--version'], 'toolchain.log').strip()
        demo = run(['lake', 'exe', 'thinker_demo'], 'demo.log')
        checks = [line for line in demo.splitlines() if line.startswith('PASS:')]
        if not checks or 'FAIL:' in demo:
            raise RuntimeError('Missing or failing executable examples')
        report['executable_checks'] = len(checks)
        print('PASS: ' + str(len(checks)) + ' executable examples', flush=True)
        run([sys.executable, 'scripts/check_cycle.py', '--out', str(RESULTS / 'native-cycle.json')],
            'native-cycle.log')
        native = json.loads((RESULTS / 'native-cycle.json').read_text())
        if native.get('status') != 'PASS':
            raise RuntimeError('Native cycle integration checks did not pass')
        report['native_cycle_checks'] = {key: value for key, value in native.items()
            if key not in ('input_sha256', 'executable_sha256')}
        print('PASS: native cycle, differential checks, IO replay and rejection controls', flush=True)
        run([sys.executable, 'scripts/check_research.py', '--out', str(RESULTS / 'native-research.json')],
            'native-research.log')
        research = json.loads((RESULTS / 'native-research.json').read_text())
        if research.get('status') != 'PASS':
            raise RuntimeError('Native research integration checks did not pass')
        report['native_research_checks'] = {key: value for key, value in research.items()
            if key not in ('input_sha256', 'executable_sha256')}
        print('PASS: native observation sequences, selection, conditional answers and boundary controls', flush=True)
        run([sys.executable, 'scripts/check_repair.py', '--out', str(RESULTS / 'interface-repair.json')],
            'interface-repair.log')
        repair = json.loads((RESULTS / 'interface-repair.json').read_text())
        if repair.get('status') != 'PASS':
            raise RuntimeError('Native interface repair checks did not pass')
        report['interface_repair_checks'] = repair
        print('PASS: interface sufficiency, counterexample screening and rejection controls', flush=True)
        output = run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Audit.lean'], 'audit.log')
        matches = [line[len('THINKER_AUDIT '):] for line in output.splitlines() if line.startswith('THINKER_AUDIT ')]
        if len(matches) != 1:
            raise RuntimeError('Missing or ambiguous Lean audit result')
        audit = json.loads(matches[0])
        if audit['status'] != 'PASS':
            raise RuntimeError('Lean axiom audit did not pass')
        (RESULTS / 'axioms.json').write_text(json.dumps(audit, indent=2) + '\n', encoding='utf-8')
        report['named_source_theorems'] = sum(len(re.findall(r'^theorem\s+', p.read_text(), re.M)) for p in sources)
        report['audited_theorem_declarations_including_generated'] = audit['theorem_declarations']
        report['axioms_used'] = sorted({a for entry in audit['entries'] for a in entry['axioms']})
        report['executables_sha256'] = {
            name: hashlib.sha256((ROOT / '.lake/build/bin' / name).read_bytes()).hexdigest()
            for name in ('thinker_demo', 'thinker_policy_oracle', 'thinker_catalogue_oracle',
                         'thinker_cycle', 'thinker_research', 'thinker_evidence', 'thinker_repair')}
        report['status'] = 'PASS'
        print('PASS: ' + str(audit['theorem_declarations']) + ' theorem declarations audited (including generated)', flush=True)
        print('Named source theorems: ' + str(report['named_source_theorems']), flush=True)
        print('Axioms used: ' + ', '.join(report['axioms_used']), flush=True)
    except (OSError, RuntimeError, ValueError, KeyError) as exc:
        report['status'] = 'FAIL'
        report['error'] = str(exc)
        print(str(exc), file=sys.stderr)
        write_report(report)
        return 1
    write_report(report)
    print('Report: ' + str(RESULTS / 'verification.json'))
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results-dir', type=Path,
        help='Write a fresh audit without replacing earlier receipts.')
    options = parser.parse_args()
    if options.results_dir is not None:
        RESULTS = options.results_dir.resolve()
        if ROOT / 'results' in (RESULTS, *RESULTS.parents):
            parser.error('The original results directory is reserved for historical receipts.')
    sys.exit(main())
