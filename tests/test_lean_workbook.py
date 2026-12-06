"""Workbook publishing checks; set LEAN to a Lean 4.36.0 executable for compilation."""
import os
import shutil
import subprocess
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / 'books/private/lean-ch07-10-workbook-ja'
TITLE = 'Theorem Proving in Lean 4 第7〜10章 演習ノート'


class WorkbookParser(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.answers = {}
        self.divs = []
        self.article = None
        self.capture = False
        self.downloads = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'article':
            self.article = attrs.get('data-id')
        if tag == 'div':
            self.divs.append('answer-code' in attrs.get('class', '').split())
        if tag == 'code' and self.article and any(self.divs):
            self.capture = True
            self.answers[self.article] = ''
        if tag == 'a' and 'download' in attrs:
            self.downloads.append((attrs['href'], attrs['download']))

    def handle_endtag(self, tag):
        if tag == 'div':
            self.divs.pop()
        if tag == 'code':
            self.capture = False
        if tag == 'article':
            self.article = None

    def handle_data(self, data):
        if self.capture:
            self.answers[self.article] += data


class LeanWorkbookTests(unittest.TestCase):
    def test_public_metadata_and_downloads(self):
        text = (BOOK / 'index.html').read_text()
        parsed = WorkbookParser(text)
        self.assertIn('<title>' + TITLE + '</title>', text)
        self.assertIn(TITLE, (ROOT / 'books/private/index.html').read_text())
        self.assertNotIn(TITLE, (ROOT / 'books/index.html').read_text())
        self.assertIn('name="robots" content="noindex, nofollow, noarchive, nosnippet"', text)
        self.assertEqual(set(parsed.answers), {f'{i:02}' for i in range(1, 29)})
        self.assertEqual(len(parsed.downloads), 2)
        for href, filename in parsed.downloads:
            self.assertEqual(href, filename)
            self.assertTrue((BOOK / href).is_file())
        for stale in ['手元の改訂', 'コンパイルできる環境がここにない', 'コンパイル未検証', 'コードは未実行']:
            self.assertNotIn(stale, text)
        self.assertEqual((BOOK / 'lean-toolchain').read_text().strip(), 'leanprover/lean4:v4.36.0')

    def test_lean_compilation(self):
        lean = os.environ.get('LEAN') or shutil.which('lean')
        if not lean:
            self.skipTest('set LEAN to a Lean 4.36.0 executable')
        version = subprocess.run([lean, '--version'], capture_output=True, text=True, check=True)
        self.assertIn('version 4.36.0,', version.stdout)
        with tempfile.TemporaryDirectory() as directory:
            def compile_file(path, allow_sorry=False):
                result = subprocess.run([lean, str(path)], cwd=BOOK, capture_output=True, text=True, timeout=60)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                if not allow_sorry:
                    self.assertNotIn('warning:', output)
            compile_file(BOOK / 'lean_ch07-10_solutions.lean')
            compile_file(BOOK / 'lean_ch07-10_exercises.lean', allow_sorry=True)
            for number, code in WorkbookParser((BOOK / 'index.html').read_text()).answers.items():
                with self.subTest(exercise=number):
                    path = Path(directory) / f'Answer{number}.lean'
                    path.write_text(f'import Lean\nnamespace Exercise{number}\n{code}\nend Exercise{number}\n')
                    compile_file(path)
