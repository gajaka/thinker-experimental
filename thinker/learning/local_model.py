"""Bounded local MLX inference behind the existing Thinker model contract."""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

from ..paper_model import validate
from .data import canonical, messages, require


MODEL_REPO = 'mlx-community/Qwen3-4B-Instruct-2507-4bit'
MODEL_REVISION = '50d427756c6b1b2fe0c0a10f67fbda1fc8e82c1b'


def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def fetch_model(output):
    """Explicit download, pinned to a revision. No download during inference."""
    from huggingface_hub import snapshot_download
    output = Path(output).resolve()
    if (output / 'thinker-model.json').exists():
        old = json.loads((output / 'thinker-model.json').read_text())
        require(old.get('repository') == MODEL_REPO and old.get('revision') == MODEL_REVISION,
                'Directory contains another model')
        for name, expected in old['files'].items():
            require(Path(name).name == name and file_sha(output / name) == expected,
                    'Existing snapshot changed; do not overwrite it')
    snapshot_download(MODEL_REPO, revision=MODEL_REVISION, local_dir=str(output),
                      allow_patterns=['*.json', '*.safetensors', '*.txt', '*.jinja', 'LICENSE', 'README.md'])
    manifest = {
        'schema_version': 1, 'repository': MODEL_REPO, 'revision': MODEL_REVISION,
        'upstream_model': 'Qwen/Qwen3-4B-Instruct-2507', 'license': 'Apache-2.0',
        'role': 'pretrained_baseline', 'thinker_trained': False,
        'files': {str(p.relative_to(output)): file_sha(p) for p in sorted(output.iterdir())
                  if p.is_file() and p.name != 'thinker-model.json'}}
    require(any(p.endswith('.safetensors') for p in manifest['files']), 'Missing model weights')
    (output / 'thinker-model.json').write_text(json.dumps(manifest, indent=2) + '\n')
    return manifest


def check_model(folder):
    folder = Path(folder).resolve()
    manifest = json.loads((folder / 'thinker-model.json').read_text())
    require(manifest.get('schema_version') == 1 and manifest.get('revision') == MODEL_REVISION
            and manifest.get('repository') == MODEL_REPO, 'Unsupported model snapshot')
    required = {'config.json', 'tokenizer_config.json', 'tokenizer.json', 'model.safetensors', 'chat_template.jinja'}
    require(required <= set(manifest['files']), 'Incomplete model manifest')
    for name, digest in manifest['files'].items():
        require(Path(name).name == name, 'Model file must be local to its snapshot')
        require(file_sha(folder / name) == digest, 'Model file changed: ' + name)
    return manifest


class MLXModel:
    def __init__(self, model_dir, *, adapter=None, timeout=240, max_tokens=4096,
                 max_context=16384, python=None):
        self.model_dir = Path(model_dir).resolve()
        self.manifest = check_model(self.model_dir)
        self.adapter = str(Path(adapter).resolve()) if adapter else None
        self.allowed_tasks = None
        if self.adapter:
            receipt = json.loads((Path(self.adapter) / 'training-receipt.json').read_text())
            require(receipt.get('status') == 'TRAINED_UNEVALUATED', 'No successful training receipt')
            require(receipt.get('base_manifest_sha256') == file_sha(self.model_dir / 'thinker-model.json'),
                    'Adapter trained on a different model snapshot')
            require(file_sha(Path(self.adapter) / 'adapters.safetensors') == receipt.get('adapter_sha256'),
                    'Adapter weights changed')
            require(file_sha(Path(self.adapter) / 'adapter_config.json') == receipt.get('adapter_config_sha256'),
                    'Adapter configuration changed')
            self.allowed_tasks = receipt.get('allowed_tasks')
        require(1 <= timeout <= 3600 and 1 <= max_tokens < max_context <= 32768, 'Invalid inference bounds')
        self.timeout, self.max_tokens, self.max_context = timeout, max_tokens, max_context
        self.python = python or sys.executable

    def ask(self, purpose, prompt, schema, folder):
        require(self.allowed_tasks is None or purpose in self.allowed_tasks,
                'This adapter is scoped to: ' + str(self.allowed_tasks))
        folder = Path(folder).resolve()
        folder.mkdir(parents=True, exist_ok=False)
        output_limit = min(self.max_tokens, 2048) if purpose == 'four-riders-review' else self.max_tokens
        payload = {'model': str(self.model_dir), 'adapter': self.adapter,
                   'messages': messages(prompt, schema), 'max_tokens': output_limit,
                   'max_context': self.max_context, 'seed': 17, 'schema': schema}
        (folder / 'payload.json').write_text(canonical(payload))
        (folder / 'request.txt').write_text(prompt)
        (folder / 'schema.json').write_text(canonical(schema))
        receipt = {'backend': 'mlx-local', 'purpose': purpose,
                   'model_repository': self.manifest['repository'],
                   'model_revision': self.manifest['revision'],
                   'base_manifest_sha256': file_sha(self.model_dir / 'thinker-model.json'),
                   'adapter_sha256': file_sha(Path(self.adapter) / 'adapters.safetensors') if self.adapter else None,
                   'thinker_trained': bool(self.adapter), 'temperature': 0.0,
                   'max_tokens': output_limit, 'configured_max_tokens': self.max_tokens, 'max_context': self.max_context,
                   'seed': 17, 'tools_permitted': False, 'timeout_seconds': self.timeout}
        receipt['structured_generation'] = 'outlines-core JSON-schema token constraints'
        started = time.monotonic()
        environment = dict(os.environ, HF_HUB_OFFLINE='1', TRANSFORMERS_OFFLINE='1', TOKENIZERS_PARALLELISM='false')
        command = [self.python, '-m', 'thinker.learning.worker', str(folder)]
        with (folder / 'stdout.txt').open('w') as out, (folder / 'stderr.txt').open('w') as err:
            process = subprocess.Popen(command, stdout=out, stderr=err, env=environment,
                                       cwd=Path(__file__).resolve().parents[2], start_new_session=True)
            try:
                process.wait(timeout=self.timeout)
                receipt['exit_code'] = process.returncode
                require(process.returncode == 0, 'Local model failed; inspect ' + str(folder / 'stderr.txt'))
                generation = json.loads((folder / 'generation.json').read_text())
                receipt['generation'] = generation
                require(generation['finish_reason'] == 'stop', 'Output token limit reached; no partial JSON admitted')
                value = json.loads((folder / 'response.txt').read_text())
                validate(value, schema)
                (folder / 'response.json').write_text(canonical(value))
                receipt['status'] = 'STRUCTURALLY_VALID_NOT_SEMANTICALLY_VERIFIED'
                return value
            except BaseException as exc:
                receipt.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                raise
            finally:
                receipt['elapsed_seconds'] = round(time.monotonic() - started, 3)
                (folder / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
