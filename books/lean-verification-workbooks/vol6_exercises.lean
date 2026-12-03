import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.6 LTS・Simulation・言語包含
-- Lean 4.36.0・固定版 Mathlib 対応。各 namespace は独立。sorry は解答を記入する箇所。

-- 実行トレースの連結
namespace V6E01

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

theorem runs_append {Q A : Type} (M : LTS Q A)
    {s t u : Q} {xs ys : List A} (h : Runs M s xs t) (k : Runs M t ys u) :
    Runs M s (xs ++ ys) u := by
  sorry

end V6E01

-- 実行中の不変条件
namespace V6E02

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

theorem run_invariant {Q A : Type} (M : LTS Q A) (P : Q → Prop)
    (preserve : ∀ s a t, M.step s a t → P s → P t)
    {s t : Q} {w : List A} (hr : Runs M s w t) (hs : P s) : P t := by
  sorry

end V6E02

-- 前向き simulation の一歩
namespace V6E03

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

def Sim {C B A : Type} (M : LTS C A) (N : LTS B A) (R : C → B → Prop) : Prop :=
  ∀ c b a c', R c b → M.step c a c' → ∃ b', N.step b a b' ∧ R c' b'

theorem map_sim {C B A : Type} (M : LTS C A) (N : LTS B A) (f : C → B)
    (step_map : ∀ c a c', M.step c a c' → N.step (f c) a (f c')) :
    Sim M N (fun c b => f c = b) := by
  sorry

end V6E03

-- simulation を実行全体に持ち上げる
namespace V6E04

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

def Sim {C B A : Type} (M : LTS C A) (N : LTS B A) (R : C → B → Prop) : Prop :=
  ∀ c b a c', R c b → M.step c a c' → ∃ b', N.step b a b' ∧ R c' b'

theorem simulate_run {C B A : Type} (M : LTS C A) (N : LTS B A)
    (R : C → B → Prop) (H : Sim M N R)
    {c c' : C} {w : List A} (hr : Runs M c w c')
    (b : B) (hb : R c b) : ∃ b', Runs N b w b' ∧ R c' b' := by
  sorry

end V6E04

-- 初期状態とトレース言語の包含
namespace V6E05

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

def Sim {C B A : Type} (M : LTS C A) (N : LTS B A) (R : C → B → Prop) : Prop :=
  ∀ c b a c', R c b → M.step c a c' → ∃ b', N.step b a b' ∧ R c' b'

theorem simulate_run {C B A : Type} (M : LTS C A) (N : LTS B A)
    (R : C → B → Prop) (H : Sim M N R)
    {c c' : C} {w : List A} (hr : Runs M c w c')
    (b : B) (hb : R c b) : ∃ b', Runs N b w b' ∧ R c' b' := by
  induction hr generalizing b with
  | nil => exact ⟨b, Runs.nil b, hb⟩
  | cons hstep hrun ih =>
    obtain ⟨b₁, hs, hR⟩ := H _ _ _ _ hb hstep
    obtain ⟨b₂, ht, hR₂⟩ := ih b₁ hR
    exact ⟨b₂, Runs.cons hs ht, hR₂⟩

def Language {Q A : Type} (M : LTS Q A) (Init : Set Q) : Set (List A) :=
  {w | ∃ s t, s ∈ Init ∧ Runs M s w t}

theorem language_inclusion {C B A : Type} (M : LTS C A) (N : LTS B A)
    (R : C → B → Prop) (H : Sim M N R) (IC : Set C) (IB : Set B)
    (init : ∀ c ∈ IC, ∃ b ∈ IB, R c b) : Language M IC ⊆ Language N IB := by
  sorry

end V6E05

-- 言語包含から安全性を移す
namespace V6E06

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

def Language {Q A : Type} (M : LTS Q A) (Init : Set Q) : Set (List A) :=
  {w | ∃ s t, s ∈ Init ∧ Runs M s w t}

theorem transfer_safety {C B A : Type} (M : LTS C A) (N : LTS B A)
    (IC : Set C) (IB : Set B) (Safe : Set (List A))
    (incl : Language M IC ⊆ Language N IB)
    (safe : Language N IB ⊆ Safe) : Language M IC ⊆ Safe := by
  sorry

end V6E06

-- トレース射影と連結
namespace V6E07

def project {A : Type} (keep : A → Bool) (w : List A) : List A := w.filter keep

theorem project_append {A : Type} (keep : A → Bool) (u v : List A) :
    project keep (u ++ v) = project keep u ++ project keep v := by
  sorry

end V6E07

-- 非観測ラベルを含む simulation
namespace V6E08

structure LTS (Q A : Type) where
  step : Q → A → Q → Prop

inductive Runs {Q A : Type} (M : LTS Q A) : Q → List A → Q → Prop where
  | nil (s : Q) : Runs M s [] s
  | cons {s t u : Q} {a : A} {w : List A} :
      M.step s a t → Runs M t w u → Runs M s (a :: w) u

def project {A : Type} (keep : A → Bool) (w : List A) : List A := w.filter keep

theorem append_runs {Q A : Type} (M : LTS Q A)
    {s t u : Q} {v w : List A} (h : Runs M s v t) (g : Runs M t w u) :
    Runs M s (v ++ w) u := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact Runs.cons hs (ih g)

theorem projected_sim {C B A : Type} (M : LTS C A) (N : LTS B A)
    (R : C → B → Prop) (keep : A → Bool)
    (sim : ∀ c a d b, R c b → M.step c a d →
      ∃ e, Runs N b (project keep [a]) e ∧ R d e)
    {c d : C} {w : List A} (h : Runs M c w d) (b : B) (hb : R c b) :
    ∃ e, Runs N b (project keep w) e ∧ R d e := by
  sorry

end V6E08
