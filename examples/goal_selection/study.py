"""Same input and skills, different goals; no per-case execution sequence."""
import argparse
import json
from pathlib import Path

from thinker.goal_analysis import GOALS
HERE = Path(__file__).resolve().parent

from thinker.sessions import validate_source, execute
from thinker.sessions import seed as seed_session


def original_request(goal='select', property_id='phi4', policy=None):
    data = json.loads((HERE/'data.json').read_text())
    return dict(version=1, origin=dict(kind='declared-input', source='arXiv:2505.00466v2',
        description='Numerical transcription of Alsomitra bounds and metrics. Check the original paper separately.'),
        data=data, goal=dict(kind=goal, property=property_id, policy=policy))


def seed(run, request):
    return seed_session(run, request)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--goal', choices=GOALS, default='select')
    ap.add_argument('--property', default='phi4')
    ap.add_argument('--input', type=Path, help='Complete typed request; otherwise use the supplied numerical transcription.')
    args=ap.parse_args()
    request=json.loads(args.input.read_text()) if args.input else original_request(args.goal,args.property)
    print(json.dumps(execute(seed(args.out,request)), indent=2))


if __name__=='__main__': main()
