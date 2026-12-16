"""Check a unit conversion only; this does not test EEG artifact separation."""
from fractions import Fraction
from pathlib import Path
import json


rates = {'cycling_50_per_minute': Fraction(50, 60),
         'metronome_100_per_minute': Fraction(100, 60),
         'stimulus_hz': Fraction(15)}
assert rates['cycling_50_per_minute'] == Fraction(5, 6)
assert rates['stimulus_hz'] > rates['cycling_50_per_minute']
assert rates['stimulus_hz'] > rates['metronome_100_per_minute']
report = {
    'method': 'Exact rational arithmetic using Python fractions.Fraction',
    'inputs': 'Declared protocol rates, not measured time series',
    'rates_hz': {k: str(v) for k, v in rates.items()},
    'result': '15 Hz exceeds both declared fundamental rates.',
    'scope': 'Numerical unit conversion only. No conclusion about harmonic or broadband contamination, artifact removal, or neural origin follows.',
    'locations': ['Review PDF p.12', 'Bullock 2017 PDF p.3 (journal p.607)']
}

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out/"summary.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))
