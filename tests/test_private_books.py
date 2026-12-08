"""Unlisted book collection: migration, crawl policy, links, and import integrity."""
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit
from urllib.robotparser import RobotFileParser

from scripts.check_lean_verification_workbooks import Page

ROOT = Path(__file__).resolve().parents[1]
PRIVATE = ROOT / 'books/private'
WORKBOOKS = ('lean-verification-workbooks',)


class PrivateBooksTests(unittest.TestCase):
    def test_independent_index_and_removed_old_locations(self):
        index = Page((PRIVATE / 'index.html').read_text())
        links = {href for href, _ in index.links}
        self.assertTrue({'academic_english_composition_ja.html',
                         'algorithmic_problem_solving_ja.html',
                         'lean_recursion_induction_focus_ja_v2.html',
                         'lean_search_guide_ja.html',
                         *(name + '/' for name in WORKBOOKS)} <= links)
        for removed in ('lean_recursion_induction_ja.html', 'lean_recursion_induction_examples.lean'):
            self.assertFalse((PRIVATE / removed).exists())
            self.assertNotIn(removed, (PRIVATE / 'index.html').read_text())
        self.assertFalse((PRIVATE / 'lean-ch07-10-workbook-ja').exists())
        self.assertNotIn('lean-ch07-10-workbook-ja/', links)
        self.assertTrue((ROOT / 'books/lean-ch07-10-workbook-ja/index.html').is_file())
        for name in WORKBOOKS:
            self.assertFalse((ROOT / 'books' / name).exists())

    def test_no_inbound_links_from_public_html(self):
        for path in ROOT.rglob('*.html'):
            if PRIVATE in path.parents or '.git' in path.parts:
                continue
            for href, _ in Page(path.read_text()).links:
                target = urlsplit(urljoin('https://mkakh.github.io/' + path.relative_to(ROOT).as_posix(), href))
                if target.netloc != 'mkakh.github.io':
                    continue
                urlpath = unquote(target.path)
                self.assertFalse(urlpath == '/books/private' or urlpath.startswith('/books/private/'), (path, href))
                for name in WORKBOOKS:
                    self.assertFalse(urlpath.startswith('/books/' + name), (path, href))

    def test_private_pages_crawl_policy_and_links(self):
        robots_text = (ROOT / 'robots.txt').read_text()
        self.assertIn('Disallow: /books/private/', robots_text)
        self.assertIn('Disallow: /books/private$', robots_text)
        robots = RobotFileParser()
        robots.parse(robots_text.splitlines())
        for path in [*PRIVATE.rglob('*.html'), ROOT / 'books/lean-ch07-10-workbook-ja/index.html']:
            text = path.read_text()
            self.assertTrue(text.lstrip().lower().startswith('<!doctype html>'), path)
            page = Page(text)
            self.assertEqual(page.robots, 'noindex, nofollow, noarchive, nosnippet', path)
            self.assertEqual(len(page.ids), len(set(page.ids)), path)
            self.assertFalse(robots.can_fetch('*', '/' + path.relative_to(ROOT).as_posix()), path)
            self.assertFalse(page.assets, (path, page.assets))
            for href, download in page.links:
                target = urlsplit(urljoin('https://mkakh.github.io/' + path.relative_to(ROOT).as_posix(), href))
                if target.netloc != 'mkakh.github.io':
                    continue
                dest = ROOT / unquote(target.path).lstrip('/')
                self.assertTrue(dest.exists(), (path, href))
                if dest.is_dir():
                    dest /= 'index.html'
                self.assertTrue(dest.is_file(), (path, href))
                if target.fragment:
                    self.assertIn(unquote(target.fragment), Page(dest.read_text()).ids, (path, href))
                if download is not None:
                    self.assertTrue(dest.is_file())
            for code in page.scripts:
                with tempfile.NamedTemporaryFile(mode='w', suffix='.js') as temp:
                    temp.write(code)
                    temp.flush()
                    subprocess.run(['node', '--check', temp.name], check=True, capture_output=True)

    def test_imported_exercises_and_tested_algorithm_sources(self):
        english = Page((PRIVATE / 'academic_english_composition_ja.html').read_text())
        algorithms = Page((PRIVATE / 'algorithmic_problem_solving_ja.html').read_text())
        self.assertEqual(len(english.exercises), 32)
        self.assertEqual(len(algorithms.exercises), 24)
        self.assertEqual(len(algorithms.blocks), 25)
        source = (PRIVATE / 'algorithm_tests.cpp').read_text()
        for name, block in zip(algorithms.exercises, algorithms.blocks[1:]):
            namespace = name.replace('.', '_')
            tested = source.split('namespace ' + namespace + ' {\n', 1)[1].split('void test()', 1)[0]
            self.assertEqual(re.sub(r'\s+', '', block), re.sub(r'\s+', '', tested), name)
        text = (PRIVATE / 'algorithmic_problem_solving_ja.html').read_text()
        self.assertNotIn('Leanで証明項からタクティクへ進んだ経験', text)
        self.assertNotIn('LLMの推敲に依存', (PRIVATE / 'academic_english_composition_ja.html').read_text())
