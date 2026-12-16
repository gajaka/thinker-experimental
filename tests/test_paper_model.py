"""Exercise the external inference process boundary with a local fake CLI."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from thinker.paper_model import CodexModel, obj, TEXT


class PaperModelTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
    def tearDown(self):self.tmp.cleanup()
    def executable(self, behavior):
        path=self.root/'fake-codex'
        path.write_text('#!'+sys.executable+'\n'+'''
import json,sys,time
from pathlib import Path
if '--version' in sys.argv:
    print('fake-cli-for-control-tests');sys.exit(0)
destination=Path(sys.argv[sys.argv.index('--output-last-message')+1])
(destination.parent/'received.json').write_text(json.dumps(sys.argv[1:]))
prompt=sys.stdin.read()
'''+behavior)
        path.chmod(0o700);return str(path)
    def test_process_receives_schema_and_restrictions(self):
        exe=self.executable("destination.write_text('{\"value\":\"ok\"}')\n")
        folder=self.root/'call'
        result=CodexModel(exe).ask('test','Read data',obj(value=TEXT),folder)
        self.assertEqual(result,{'value':'ok'})
        args=json.loads((folder/'received.json').read_text())
        for flag in ('--ephemeral','--ignore-user-config','--ignore-rules','--output-schema'):
            self.assertIn(flag,args)
        self.assertIn('read-only',args);self.assertIn('web_search="disabled"',args)
        self.assertFalse(json.loads((folder/'receipt.json').read_text())['tools_permitted'])
    def test_unexpected_tool_event_rejected(self):
        exe=self.executable("destination.write_text('{\"value\":\"ok\"}')\nprint(json.dumps({'item':{'type':'command_execution'}}))\n")
        with self.assertRaisesRegex(ValueError,'Unexpected backend item'):
            CodexModel(exe).ask('test','data',obj(value=TEXT),self.root/'call')
    def test_backend_failure_not_a_successful_empty_answer(self):
        exe=self.executable('sys.exit(9)\n');folder=self.root/'call'
        with self.assertRaisesRegex(ValueError,'backend failed'):
            CodexModel(exe).ask('test','data',obj(value=TEXT),folder)
        self.assertEqual(json.loads((folder/'receipt.json').read_text())['exit_code'],9)
    def test_timeout_preserves_failure_receipt(self):
        exe=self.executable('time.sleep(10)\n');folder=self.root/'call'
        with self.assertRaises(subprocess.TimeoutExpired):
            CodexModel(exe,timeout=1).ask('test','data',obj(value=TEXT),folder)
        self.assertEqual(json.loads((folder/'receipt.json').read_text())['failure'],'timeout or interruption')


if __name__=='__main__':unittest.main()
