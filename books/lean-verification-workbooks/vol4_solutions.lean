import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.4 モナド・停止性測度
-- Lean 4.36.0・固定版 Mathlib 対応。各 namespace は独立。全解答をコンパイル確認済み。

-- Option の合成：成功と失敗
namespace V4E01

theorem bind_success {α β : Type} (u : Option α) (f : α → Option β) (b : β)
    (h : (do let a ← u; f a) = some b) :
    ∃ a, u = some a ∧ f a = some b := by
  cases u with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

end V4E01

-- Option の合成：途中で失敗
namespace V4E02

theorem fold_fail_head {X S : Type} (f : S → X → Option S)
    (s : S) (x : X) (xs : List X) (h : f s x = none) :
    (x :: xs).foldlM f s = none := by
  simp [List.foldlM_cons, h]

end V4E02

-- foldlM の成功と不変条件
namespace V4E03

theorem foldlM_preserves {X S : Type}
    (f : S → X → Option S) (xs : List X) (P : S → Prop)
    (step : ∀ s x, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, ht, hPt⟩ := step s x hs
    obtain ⟨r, hr, hPr⟩ := ih t hPt
    exact ⟨r, by simpa [List.foldlM_cons, ht] using hr, hPr⟩

end V4E03

-- 成功したときだけ成り立つ性質
namespace V4E04

theorem foldlM_sound {X S : Type} (f : S → X → Option S)
    (P : S → Prop) (xs : List X)
    (step : ∀ s x t, P s → f s x = some t → P t)
    (s r : S) (hs : P s) (hr : xs.foldlM f s = some r) : P r := by
  induction xs generalizing s with
  | nil =>
    change some s = some r at hr
    have he : s = r := Option.some.inj hr
    exact he ▸ hs
  | cons x xs ih =>
    cases hf : f s x with
    | none => simp [List.foldlM_cons, hf] at hr
    | some t =>
      apply ih t (step s x t hs hf)
      simpa [List.foldlM_cons, hf] using hr

end V4E04

-- 有限集合から要素を除くと厳密に減る
namespace V4E05

theorem erase_decreases {α : Type} [DecidableEq α]
    (U : Finset α) (x : α) (hx : x ∈ U) : (U.erase x).card < U.card := by
  exact Finset.card_erase_lt_of_mem hx

end V4E05

-- 未訪問集合の厳密な減少
namespace V4E06

theorem remaining_decreases {α : Type} [DecidableEq α]
    (U V W : Finset α) (x : α)
    (hsub : V ⊆ W) (hx : x ∈ U) (hfresh : x ∉ W) :
    (U \ insert x W).card < (U \ V).card := by
  have hsub' : U \ insert x W ⊆ U \ V := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
    exact ⟨hy.1, fun hv => hy.2 (Or.inr (hsub hv))⟩
  have hxOld : x ∈ U \ V := Finset.mem_sdiff.mpr ⟨hx, fun hv => hfresh (hsub hv)⟩
  have hxNew : x ∉ U \ insert x W := by simp
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub').mpr ⟨x, hxOld, hxNew⟩)

end V4E06

-- Set で管理する visited の測度
namespace V4E07

noncomputable def remaining {α : Type} (U : Finset α) (V : Set α) : Finset α := by
  classical
  exact U.filter (fun x => x ∉ V)

theorem remaining_insert_lt {α : Type} (U : Finset α) (V : Set α)
    (x : α) (hx : x ∈ U) (hf : x ∉ V) :
    (remaining U (insert x V)).card < (remaining U V).card := by
  classical
  have hsub : remaining U (insert x V) ⊆ remaining U V := by
    intro y hy
    simp only [remaining, Finset.mem_filter, Set.mem_insert_iff] at hy ⊢
    exact ⟨hy.1, fun hv => hy.2 (Or.inr hv)⟩
  have hxOld : x ∈ remaining U V := by simp [remaining, hx, hf]
  have hxNew : x ∉ remaining U (insert x V) := by simp [remaining]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x, hxOld, hxNew⟩)

end V4E07

-- DFS の状態に依存する減少測度
namespace V4E08

noncomputable def remaining {Q : Type} (U : Finset Q) (c : Q) (V : Set Q) : Nat := by
  classical
  exact (U.filter (fun q => q ∉ insert c V)).card

theorem remaining_child_lt {Q : Type} (U : Finset Q) (c d : Q)
    (V W : Set Q) (hg : insert c V ⊆ W) (hd : d ∈ U) (fresh : d ∉ W) :
    remaining U d W < remaining U c V := by
  classical
  let S := U.filter (fun q => q ∉ insert c V)
  let T := U.filter (fun q => q ∉ insert d W)
  have hsub : T ⊆ S := by
    apply Finset.monotone_filter_right U
    intro q _ hn hp
    exact hn (Set.mem_insert_of_mem d (hg hp))
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, fun h => fresh (hg h)⟩
  have hdT : d ∉ T := by simp [T]
  have hproper : T ⊂ S := (Finset.ssubset_iff_of_subset hsub).mpr ⟨d, hdS, hdT⟩
  show T.card < S.card
  exact Finset.card_lt_card hproper

end V4E08

-- 後続リストに限定した monadic fold の全域性
namespace V4E09

theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, hstep, ht⟩ := step x List.mem_cons_self s hs
    have tailStep : ∀ y ∈ xs, ∀ u, P u → ∃ v, f u y = some v ∧ P v := by
      intro y hy u hu
      exact step y (List.mem_cons_of_mem x hy) u hu
    obtain ⟨u, htail, hu⟩ := ih tailStep t ht
    refine ⟨u, ?_, hu⟩
    simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]

end V4E09
