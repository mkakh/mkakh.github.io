import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.4 モナド・停止性測度
-- Lean 4.36.0・固定版 Mathlib 対応。各 namespace は独立。sorry は解答を記入する箇所。

-- Option の合成：成功と失敗
namespace V4E01

theorem bind_success {α β : Type} (u : Option α) (f : α → Option β) (b : β)
    (h : (do let a ← u; f a) = some b) :
    ∃ a, u = some a ∧ f a = some b := by
  sorry

end V4E01

-- Option の合成：途中で失敗
namespace V4E02

theorem fold_fail_head {X S : Type} (f : S → X → Option S)
    (s : S) (x : X) (xs : List X) (h : f s x = none) :
    (x :: xs).foldlM f s = none := by
  sorry

end V4E02

-- foldlM の成功と不変条件
namespace V4E03

theorem foldlM_preserves {X S : Type}
    (f : S → X → Option S) (xs : List X) (P : S → Prop)
    (step : ∀ s x, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  sorry

end V4E03

-- 成功したときだけ成り立つ性質
namespace V4E04

theorem foldlM_sound {X S : Type} (f : S → X → Option S)
    (P : S → Prop) (xs : List X)
    (step : ∀ s x t, P s → f s x = some t → P t)
    (s r : S) (hs : P s) (hr : xs.foldlM f s = some r) : P r := by
  sorry

end V4E04

-- 有限集合から要素を除くと厳密に減る
namespace V4E05

theorem erase_decreases {α : Type} [DecidableEq α]
    (U : Finset α) (x : α) (hx : x ∈ U) : (U.erase x).card < U.card := by
  sorry

end V4E05

-- 未訪問集合の厳密な減少
namespace V4E06

theorem remaining_decreases {α : Type} [DecidableEq α]
    (U V W : Finset α) (x : α)
    (hsub : V ⊆ W) (hx : x ∈ U) (hfresh : x ∉ W) :
    (U \ insert x W).card < (U \ V).card := by
  sorry

end V4E06

-- Set で管理する visited の測度
namespace V4E07

noncomputable def remaining {α : Type} (U : Finset α) (V : Set α) : Finset α := by
  classical
  exact U.filter (fun x => x ∉ V)

theorem remaining_insert_lt {α : Type} (U : Finset α) (V : Set α)
    (x : α) (hx : x ∈ U) (hf : x ∉ V) :
    (remaining U (insert x V)).card < (remaining U V).card := by
  sorry

end V4E07

-- DFS の状態に依存する減少測度
namespace V4E08

noncomputable def remaining {Q : Type} (U : Finset Q) (c : Q) (V : Set Q) : Nat := by
  classical
  exact (U.filter (fun q => q ∉ insert c V)).card

theorem remaining_child_lt {Q : Type} (U : Finset Q) (c d : Q)
    (V W : Set Q) (hg : insert c V ⊆ W) (hd : d ∈ U) (fresh : d ∉ W) :
    remaining U d W < remaining U c V := by
  sorry

end V4E08

-- 後続リストに限定した monadic fold の全域性
namespace V4E09

theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  sorry

end V4E09
