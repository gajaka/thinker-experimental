"""Child-process GPU worker: local weights, fixed limits, no tool dispatcher."""
import importlib.metadata
import json
from pathlib import Path
import sys


def run(folder):
    import mlx.core as mx
    from mlx_lm import load, stream_generate
    from mlx_lm.sample_utils import make_sampler
    import outlines
    from outlines.backends.outlines_core import OutlinesCoreBackend
    folder = Path(folder)
    payload = json.loads((folder / 'payload.json').read_text())
    mx.random.seed(payload['seed'])
    model, tokenizer = load(payload['model'], adapter_path=payload['adapter'],
                            tokenizer_config={'trust_remote_code': False})
    tokens = tokenizer.apply_chat_template(payload['messages'], tokenize=True,
                                          return_dict=False, add_generation_prompt=True)
    if len(tokens) + payload['max_tokens'] > payload['max_context']:
        raise ValueError('Input plus output exceeds declared context; refuse silent truncation')
    # Compile token constraints before generation. No unstructured fallback and
    # no post-hoc insertion of required fields or alteration of semantic output.
    grammar = OutlinesCoreBackend(outlines.from_mlxlm(model, tokenizer))
    processor = grammar.get_json_schema_logits_processor(json.dumps(payload['schema']))
    last = None
    with (folder / 'response.txt').open('w') as output:
        for part in stream_generate(model, tokenizer, prompt=tokens,
                                    max_tokens=payload['max_tokens'], sampler=make_sampler(temp=0.0),
                                    logits_processors=[processor]):
            output.write(part.text)
            output.flush()
            last = part
    if last is None:
        raise ValueError('Model produced no output')
    stats = {key: getattr(last, key, None) for key in
             ('prompt_tokens', 'generation_tokens', 'prompt_tps', 'generation_tps', 'peak_memory', 'finish_reason')}
    stats['packages'] = {name: importlib.metadata.version(name) for name in
                         ('mlx-lm', 'mlx', 'transformers', 'tokenizers', 'outlines', 'outlines-core')}
    (folder / 'generation.json').write_text(json.dumps(stats, indent=2) + '\n')


if __name__ == '__main__':
    run(sys.argv[1])
