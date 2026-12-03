"""Regression checks for the public Vol.2–6 workbook collection."""
import os
import re
import unittest
import zipfile
from scripts.check_lean_verification_workbooks import BOOK, check_compilation, check_static


class VerificationWorkbookTests(unittest.TestCase):
    def test_pages_and_sources(self):
        self.assertEqual(len(check_static()), 50)

    def test_recursive_edition_and_public_copy(self):
        solutions = (BOOK / 'vol5_solutions.lean').read_text()
        self.assertEqual(solutions.count('termination_by Internal.remaining M c W'), 3)
        self.assertIn('termination_by U.card', solutions)
        self.assertNotIn('byMeasure', solutions)
        for path in BOOK.iterdir():
            if path.suffix not in {'.html', '.lean', '.txt'}:
                continue
            text = path.read_text()
            self.assertIsNone(re.search(r'Pipeline|貼付資料|今回の添付|未コンパイル|改訂精選版|旧版の進捗', text), path.name)

    def test_clean_download_bundle(self):
        with zipfile.ZipFile(BOOK / 'lean-verification-workbooks.zip') as archive:
            names = archive.namelist()
            expected = {p.name for p in BOOK.iterdir() if p.suffix != '.zip'}
            self.assertEqual(set(names), expected)
            self.assertEqual(len(names), len(expected))
            for name in names:
                self.assertNotIn('/', name)
                self.assertEqual(archive.read(name), (BOOK / name).read_bytes())

    @unittest.skipUnless(os.environ.get('MATHLIB_PROJECT'), 'set MATHLIB_PROJECT to run pinned Lean compilation')
    def test_compilation(self):
        check_compilation(os.environ['MATHLIB_PROJECT'], check_static())
