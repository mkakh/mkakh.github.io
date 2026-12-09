"""Search guide integrity and optional isolated Lean elaboration.

Set LEAN_SEARCH_MATHLIB to a prepared Mathlib v4.36.0 checkout and put
its matching lake/lean on PATH. Search responses are fixtures, not retrieval tests.
"""
import json
import os
import subprocess
import tempfile
import threading
import unittest
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

from scripts.check_lean_verification_workbooks import Page

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / 'books/private/lean_search_guide_ja.html'


def extracted_source():
    imports = ['import Mathlib.Data.Finset.Card']
    bodies = []
    for block in Page(GUIDE.read_text()).blocks:
        # These two blocks are Infoview states, not Lean declarations.
        if block.startswith(('n m :', 'α :')):
            continue
        lines = []
        for line in block.splitlines():
            if line.startswith('import '):
                imports.append(line)
            else:
                lines.append(line)
        bodies.append('\n'.join(lines))
    return '\n'.join(dict.fromkeys(imports)) + '\n\n' + '\n\n'.join(bodies)


class GuideTests(unittest.TestCase):
    def test_code_and_verification_scope(self):
        text = GUIDE.read_text()
        self.assertEqual(len(Page(text).blocks), 10)
        self.assertIn('exact Finset.card_lt_card h', extracted_source())
        self.assertIn('ローカルのテスト応答', text)
        self.assertIn('実サーバーでの検索結果は未確認', text)
        self.assertNotIn('コンパイルは確認していない', text)
        self.assertIn('Finset.card, ⊢ _ = _', text)

    @unittest.skipUnless(os.environ.get('LEAN_SEARCH_MATHLIB'), 'matching Mathlib checkout not configured')
    def test_rendered_examples_elaborate_with_fixture_responses(self):
        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):
                data = ({'hits': [{'name': 'True.intro', 'type': 'True'}]}
                        if self.path.startswith('/loogle') else
                        [{'name': 'True.intro', 'formal_type': 'True'}])
                self.reply(data)

            def do_POST(self):
                self.rfile.read(int(self.headers.get('Content-Length', '0')))
                self.reply([[{'result': {'name': ['True', 'intro'], 'type': 'True'}}]])

            def reply(self, data):
                self.send_response(200)
                self.end_headers()
                self.wfile.write(json.dumps(data).encode())

            def log_message(self, *_args):
                pass

        server = HTTPServer(('127.0.0.1', 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        base = f'http://127.0.0.1:{server.server_port}'
        env = dict(os.environ,
                   LEANSEARCHCLIENT_LOOGLE_API_URL=base + '/loogle',
                   LEANSEARCHCLIENT_LEANSEARCH_API_URL=base + '/leansearch',
                   LEANSEARCHCLIENT_LEANSTATESEARCH_API_URL=base + '/state')
        try:
            with tempfile.NamedTemporaryFile(mode='w', suffix='.lean') as lean:
                lean.write(extracted_source())
                lean.flush()
                result = subprocess.run(['lake', 'env', 'lean', '-j1', lean.name],
                                        cwd=env['LEAN_SEARCH_MATHLIB'], env=env,
                                        text=True, capture_output=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        finally:
            server.shutdown()
            server.server_close()
            thread.join()
