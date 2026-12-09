"""Check the supplied focus note without rewriting its teaching content."""
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts.check_lean_verification_workbooks import Page

ROOT = Path(__file__).resolve().parents[1]
NOTE = ROOT / 'books/private/lean_recursion_induction_focus_ja_v2.html'


class FocusNoteTests(unittest.TestCase):
    def test_complete_snippets_and_footer(self):
        text = NOTE.read_text()
        blocks = Page(text).blocks
        definitions = [b for b in blocks if b.startswith(('def ', 'partial def ', 'theorem '))]
        self.assertEqual(len(definitions), 10)
        self.assertNotRegex('\n'.join(definitions), r'\b(sorry|admit|axiom|unsafe)\b|\.\.\.')
        self.assertIn('partial def infIncr', definitions[0])
        self.assertNotIn('未コンパイル', text)
        self.assertNotIn('コンパイル未確認', text)
        self.assertNotIn('Lean がない', text)
        self.assertIn('simp only [dite_eq_right h]', text)
        self.assertEqual([i for i in Page(text).ids],
                         ['recursion', 'map', 'struct', 'wf', 'ind', 'strong-wf', 'dfs'])

    @unittest.skipUnless(os.environ.get('LEAN_BIN'), 'Set LEAN_BIN to Lean 4.36.0')
    def test_extracted_lean_and_tactic_contexts(self):
        lean = os.environ['LEAN_BIN']
        version = subprocess.check_output([lean, '--version'], text=True)
        self.assertIn('version 4.36.0,', version)
        blocks = Page(NOTE.read_text()).blocks
        definitions = [b for b in blocks if b.startswith(('def ', 'partial def ', 'theorem '))]
        nat_skeleton = next(b for b in blocks if b.startswith('induction n with'))
        list_skeleton = next(b for b in blocks if b.startswith('induction xs with'))
        nat_proof = nat_skeleton.replace('| zero => ...', '| zero => exact h0').replace(
            '| succ n ih => ...', '| succ n ih => exact hs n ih')
        list_proof = list_skeleton.replace('| nil => ...', '| nil => exact h0').replace(
            '| cons x xs ih => ...', '| cons x xs ih => exact hs x xs ih')
        source = 'import Lean\nnamespace FocusCheck\n' + '\n\n'.join(definitions)
        source += '''
example (P : Nat → Prop) (h0 : P 0)
    (hs : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by
'''
        source += '\n'.join('  ' + line for line in nat_proof.splitlines()) + '\n'
        source += '''
example (P : List Nat → Prop) (h0 : P [])
    (hs : ∀ x xs, P xs → P (x :: xs)) (xs : List Nat) : P xs := by
'''
        source += '\n'.join('  ' + line for line in list_proof.splitlines()) + '\n'
        source += '''
example (n : Nat) : halveSteps n ≤ n := by
  induction n using halveSteps.induct with
  | case1 => simp [halveSteps]
  | case2 n h ih =>
      rw [halveSteps]
      simp only [dite_eq_right h]
      omega
example (n : Nat) : halveSteps n ≤ n := by
  fun_induction halveSteps n <;> omega
example : halveSteps 20 = 5 := by native_decide
example : phaseSteps 2 0 = 8 := by native_decide
example : sumTo 5 = 15 := by decide
example : count [2, 4, 6] = 3 := by decide
example : countDown 4 = 4 := by decide
example : down 4 = 4 := by decide
example : twice 4 = 8 := by decide
end FocusCheck
'''
        added = next(b for b in blocks if b.startswith('-- 通常の自然数帰納法'))
        chunks = [part.strip() for part in re.split(r'^-- .+$', added, flags=re.M) if part.strip()]
        self.assertEqual(len(chunks), 4)
        ordinary = chunks[0].replace('| zero => ...', '| zero => exact h0').replace(
            '| succ k ih => ...', '| succ k ih => exact hs k ih')
        strong = chunks[1].replace('| ind n ih => ...', '| ind n ih => exact step n ih')
        extra = 'example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n+1)) (n : Nat) : P n := by' + chr(10)
        extra += chr(10).join('  ' + line for line in ordinary.splitlines()) + chr(10)
        extra += 'example (P : Nat → Prop) (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by' + chr(10)
        extra += chr(10).join('  ' + line for line in strong.splitlines()) + chr(10)
        extra += 'example (P : Nat → Prop) (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by' + chr(10)
        extra += '  ' + chunks[2] + chr(10) + '  case h n ih => exact step n ih' + chr(10)
        extra += 'example {S : Type} {R : S → S → Prop} (wf : WellFounded R) (P : S → Prop) (step : ∀ x, (∀ y, R y x → P y) → P x) (x : S) : P x := by' + chr(10)
        extra += '  ' + chunks[3] + chr(10) + '  case h x ih => exact step x ih' + chr(10)
        source = source.replace('end FocusCheck', extra + 'end FocusCheck')
        # infIncr is a deliberate nonterminating example: elaborate, never evaluate it.
        self.assertNotRegex(source, r'#eval\s+infIncr')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'Focus.lean'
            path.write_text(source)
            result = subprocess.run([lean, '-j1', str(path)], capture_output=True,
                                    text=True, cwd=directory, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, '')
