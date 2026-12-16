"""Use the existing journal protocol as the sole graph writer."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('thinker_graph_protocol', ROOT / '.agents/skills/thinker/scripts/graph.py')
graph = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graph)


def read_graph(run):
    return graph.replay(graph.read(run / 'journal.json'), run)
