"""Formal induction principles: runnable-source parity and teaching safeguards."""
import os
import re
import subprocess
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path

from scripts.check_lean_verification_workbooks import Page

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / 'books/private'
HTML = BOOK / 'lean_recursion_induction_ja.html'
SOURCE = BOOK / 'lean_recursion_induction_examples.lean'


class Lesson(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.runnable = []
        self.conceptual = []
        self.checks = 0
        self.current = None
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'article' and attrs.get('class') == 'self-check':
            self.checks += 1
        if tag == 'pre':
            self.current = (attrs.get('data-lean') == 'true', [])

    def handle_data(self, data):
        if self.current is not None:
            self.current[1].append(data)

    def handle_endtag(self, tag):
        if tag == 'pre' and self.current is not None:
            target = self.runnable if self.current[0] else self.conceptual
            target.append(''.join(self.current[1]))
            self.current = None


class RecursionLessonTests(unittest.TestCase):
    def test_exact_download_parity_and_no_proof_holes(self):
        lesson = Lesson(HTML.read_text())
        source = SOURCE.read_text()
        self.assertEqual(len(lesson.runnable), 8)
        self.assertEqual('\n'.join(lesson.runnable), source)
        self.assertEqual(re.findall(r'^import .+$', source, re.M), ['import Lean'])
        self.assertTrue(source.startswith('import Lean\n'))
        self.assertTrue(source.endswith('end RecursionLesson\n'))
        self.assertNotRegex(source, r'\b(sorry|admit|axiom|unsafe|partial)\b|\.\.\.|…')
        self.assertGreaterEqual(len(lesson.conceptual), 5)
        self.assertEqual(HTML.read_text().count('数式・原理の型（Leanソースではない）'), len(lesson.conceptual))
        self.assertNotIn('⊢', source)

    def test_formal_comparison_and_derivations(self):
        text = HTML.read_text()
        page = Page(text)
        ordered = ['principle', 'nat', 'measure', 'lex', 'structural',
                   'strength', 'functional', 'summary']
        self.assertEqual([i for i in page.ids if i in ordered], ordered)
        self.assertEqual(Lesson(text).checks, 0)
        for term in ['wf_iff_ind', 'ordinary_to_strong', 'strong_to_ordinary',
                     'inverse_image_ind', 'lex_ind_from_ordinary',
                     'no_nat_rank_lex', 'tail_ind', 'ind_subrelation',
                     'Progᵣ(P)', 'Ind(s) ⇒ Ind(r)', '非反射的推移閉包',
                     '述語の変換', 'definitional equality']:
            self.assertIn(term, text)
        self.assertNotIn('答えと理由', text)
        self.assertNotIn('既出の演習', text)
        self.assertNotIn('以前の会話', text)
        self.assertIn('整礎帰納法と帰納原理の比較', (BOOK / 'index.html').read_text())
        self.assertNotIn('省略箇所あり', (BOOK / 'index.html').read_text())

    def test_document_policy_and_local_links(self):
        text = HTML.read_text()
        page = Page(text)
        self.assertTrue(text.startswith('<!doctype html>'))
        self.assertEqual(page.robots, 'noindex, nofollow, noarchive, nosnippet')
        self.assertEqual(len(page.ids), len(set(page.ids)))
        self.assertFalse(page.assets)
        self.assertIn('@media(max-width:650px)', text)
        self.assertIn('.steps{grid-template-columns:1fr', text)
        for href, download in page.links:
            if href.startswith('#'):
                self.assertIn(href[1:], page.ids)
            elif href.startswith('https://'):
                self.assertTrue(href.startswith('https://lean-lang.org/'), href)
            else:
                self.assertTrue((BOOK / href).is_file(), href)
            if download is not None:
                self.assertEqual(href, download)
        for script in page.scripts:
            with tempfile.NamedTemporaryFile(mode='w', suffix='.js') as f:
                f.write(script)
                f.flush()
                subprocess.run(['node', '--check', f.name], check=True,
                               capture_output=True, text=True)

    @unittest.skipUnless(os.environ.get('LEAN_BIN'), 'Set LEAN_BIN to Lean 4.36.0')
    def test_compile_download_and_independent_html_extraction(self):
        lean = os.environ['LEAN_BIN']
        version = subprocess.run([lean, '--version'], capture_output=True,
                                 text=True, check=True).stdout
        self.assertRegex(version, r'version 4\.36\.0\b')
        with tempfile.TemporaryDirectory() as tmp:
            extracted = Path(tmp) / 'Rendered.lean'
            extracted.write_text('\n'.join(Lesson(HTML.read_text()).runnable))
            for path in [SOURCE, extracted]:
                result = subprocess.run([lean, '-j1', str(path)], cwd=tmp,
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertNotIn('sorry', result.stdout + result.stderr)
                self.assertNotIn('warning:', result.stdout + result.stderr)
                self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
