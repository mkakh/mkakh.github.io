import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.3。各 namespace は独立。検証環境は README.txt を参照。

-- 01　アキュムレータを一般化する
namespace V3E01

def collectRev {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => collectRev xs (x :: acc)

theorem collectRev_spec {α : Type} (xs acc : List α) :
    collectRev xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [collectRev]
  | cons x xs ih =>
    simp [collectRev, ih, List.reverse_cons, List.append_assoc]

end V3E01

-- 02　強い帰納法と再帰的な定理証明
namespace V3E02

theorem strong_rule (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact step n ih


theorem strong_rule_rec (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  exact step n (fun m hm => strong_rule_rec P step m)
termination_by n
decreasing_by
  exact hm

end V3E02

-- 03　fold の基本不変条件
namespace V3E03

theorem foldl_preserves {X S : Type}
    (f : S → X → S) (xs : List X) (P : S → Prop)
    (step : ∀ s x, P s → P (f s x)) (s : S) (hs : P s) :
    P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => simpa using hs
  | cons x xs ih =>
    change P (xs.foldl f (f s x))
    exact ih (f s x) (step s x hs)

end V3E03

-- 04　入力要素に条件がある fold
namespace V3E04

theorem foldl_local {X S : Type}
    (f : S → X → S) (P : S → Prop) (xs : List X)
    (step : ∀ x ∈ xs, ∀ s, P s → P (f s x))
    (s : S) (hs : P s) : P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => simpa using hs
  | cons x xs ih =>
    change P (xs.foldl f (f s x))
    apply ih
    · intro y hy t ht
      exact step y (by simp [hy]) t ht
    · exact step x (by simp) s hs

end V3E04

-- 05　訪問済み集合の単調増加
namespace V3E05

theorem fold_insert_mono {α : Type} [DecidableEq α]
    (xs : List α) (V : Finset α) :
    V ⊆ xs.foldl (fun acc x => insert x acc) V := by
  induction xs generalizing V with
  | nil => simp
  | cons x xs ih =>
    change V ⊆ xs.foldl (fun acc y => insert y acc) (insert x V)
    intro y hy
    exact ih (insert x V) (by simp [hy])

end V3E05

-- 06　fold が処理した全要素の記録
namespace V3E06

theorem fold_insert_mem {α : Type} [DecidableEq α]
    (xs : List α) (V : Finset α) (y : α) :
    y ∈ xs.foldl (fun acc x => insert x acc) V ↔ y ∈ V ∨ y ∈ xs := by
  induction xs generalizing V with
  | nil => simp
  | cons x xs ih =>
    change (y ∈ xs.foldl (fun acc z => insert z acc) (insert x V)) ↔ _
    rw [ih]
    simp only [Finset.mem_insert, List.mem_cons]
    tauto

end V3E06

-- 07　出力リストの接頭辞保存
namespace V3E07

theorem fold_output_prefix {α : Type} (xs out : List α) :
    ∃ tail, xs.foldl (fun acc x => acc ++ [x]) out = out ++ tail := by
  induction xs generalizing out with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    rcases ih (out ++ [x]) with ⟨tail, ht⟩
    refine ⟨x :: tail, ?_⟩
    change xs.foldl (fun acc y => acc ++ [y]) (out ++ [x]) = out ++ (x :: tail)
    simpa [List.append_assoc] using ht

end V3E07

-- 08　二つの不変条件を同時に保存
namespace V3E08

theorem pair_fold {X V O : Type}
    (f : V × O → X → V × O) (xs : List X)
    (P : V → Prop) (Q : O → Prop) (s : V × O)
    (hs : P s.1 ∧ Q s.2)
    (step : ∀ t x, P t.1 ∧ Q t.2 → P (f t x).1 ∧ Q (f t x).2) :
    P (xs.foldl f s).1 ∧ Q (xs.foldl f s).2 := by
  induction xs generalizing s with
  | nil => simpa using hs
  | cons x xs ih =>
    change P (xs.foldl f (f s x)).1 ∧ Q (xs.foldl f (f s x)).2
    exact ih (f s x) (step s x hs)

end V3E08

-- 09　foldlRecOn で不変条件を証明する
namespace V3E09

theorem fold_rec {X S : Type} (xs : List X) (f : S → X → S)
    (P : S → Prop) (s : S) (hs : P s)
    (step : ∀ x ∈ xs, ∀ t, P t → P (f t x)) : P (xs.foldl f s) := by
  apply List.foldlRecOn (motive := P) xs f
  · exact hs
  · intro t ht x hx
    exact step x hx t ht

end V3E09

-- 10　二つの fold を関係づける
namespace V3E10

theorem compare_fold {X S T : Type} (xs : List X)
    (f : S → X → S) (g : T → X → T) (R : S → T → Prop)
    (s : S) (t : T) (h : R s t)
    (step : ∀ x ∈ xs, ∀ u v, R u v → R (f u x) (g v x)) :
    R (xs.foldl f s) (xs.foldl g t) := by
  exact List.foldl_rel h step

end V3E10
