"""Regression checks for the public Vol.2–6 workbook collection."""
import os
import unittest
import zipfile
from scripts.check_lean_verification_workbooks import BOOK, check_compilation, check_static


class VerificationWorkbookTests(unittest.TestCase):
    def test_pages_and_sources(self):
        self.assertEqual(len(check_static()), 50)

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
