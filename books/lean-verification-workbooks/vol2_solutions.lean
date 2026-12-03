import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.2 Mathlib・集合・有限集合
-- Lean 4.36.0・固定版 Mathlib 対応。各 namespace は独立。全解答をコンパイル確認済み。

-- 補題を探す：リスト連結と所属
namespace V2E01

theorem mem_append_iff {α : Type} (a : α) (xs ys : List α) :
    a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys := by
  exact List.mem_append

end V2E01

-- リストの要素と map
namespace V2E02

theorem map_witness {α β : Type} (f : α → β) (xs : List α) (y : β)
    (hy : y ∈ xs.map f) : ∃ x ∈ xs, f x = y := by
  simpa only [List.mem_map] using hy

end V2E02

-- 集合は述語：包含と合成
namespace V2E03

theorem subset_chain {α : Type} (A B C : Set α)
    (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact hBC (hAB hx)

end V2E03

-- 集合の外延性
namespace V2E04

theorem inter_union {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

end V2E04

-- 訪問済み集合は増える
namespace V2E05

theorem insert_mono {α : Type} (V W : Set α) (x : α)
    (h : V ⊆ W) : insert x V ⊆ insert x W := by
  intro y hy
  simp only [Set.mem_insert_iff] at hy ⊢
  rcases hy with rfl | hy
  · exact Or.inl rfl
  · exact Or.inr (h hy)

end V2E05

-- 像と逆像
namespace V2E06

theorem image_preimage_subset {α β : Type} (f : α → β) (B : Set β) :
    f '' (f ⁻¹' B) ⊆ B := by
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hx

end V2E06

-- 有限集合：filter の仕様
namespace V2E07

theorem filtered_mem {α : Type} (U : Finset α)
    (P : α → Prop) [DecidablePred P] (x : α) :
    x ∈ U.filter P ↔ x ∈ U ∧ P x := by
  exact Finset.mem_filter

end V2E07

-- Set と Finset を接続する
namespace V2E08

theorem restrict_set {α : Type} (U : Finset α) (V : Set α) :
    ∃ W : Finset α, ∀ x, x ∈ W ↔ x ∈ U ∧ x ∈ V := by
  classical
  refine ⟨U.filter (fun x => x ∈ V), ?_⟩
  intro x
  exact Finset.mem_filter

end V2E08

-- 有限型全体を列挙する
namespace V2E09

theorem enumerate_all {α : Type} [Fintype α] :
    ∃ U : Finset α, ∀ x : α, x ∈ U := by
  exact ⟨Finset.univ, fun x => Finset.mem_univ x⟩

end V2E09

-- 包含から濃度の比較へ
namespace V2E10

theorem card_mono {α : Type} (A B : Finset α)
    (h : A ⊆ B) : A.card ≤ B.card := by
  exact Finset.card_le_card h

end V2E10

-- 差集合と単調性の反転
namespace V2E11

theorem remaining_antitone {α : Type} [DecidableEq α]
    (U V W : Finset α) (h : V ⊆ W) : U \ W ⊆ U \ V := by
  intro x hx
  simp only [Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, fun hv => hx.2 (h hv)⟩

end V2E11

-- リストから有限集合へ
namespace V2E12

theorem toFinset_append_eq {α : Type} [DecidableEq α]
    (xs ys : List α) : (xs ++ ys).toFinset = xs.toFinset ∪ ys.toFinset := by
  ext x
  simp

end V2E12

-- 有限遷移集合から後続を抽出する
namespace V2E13

theorem dest_support {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (E : Finset (Q × A × Q)) (c : Q) (e : A × Q)
    (h : e ∈ (E.filter (fun t => t.1 = c)).image (fun t => t.2)) :
    e.2 ∈ E.image (fun t => t.2.2) := by
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1,
    congrArg Prod.snd he⟩

end V2E13

-- 有限集合のリスト化と選択
namespace V2E14

noncomputable def enumerate {α : Type} [DecidableEq α] (U : Finset α) : List α :=
  Classical.choose (show ∃ xs : List α, xs.toFinset = U ∧ xs.Nodup from
    ⟨U.toList, by simp, Finset.nodup_toList _⟩)

theorem enumerate_spec {α : Type} [DecidableEq α] (U : Finset α) :
    (enumerate U).toFinset = U ∧ (enumerate U).Nodup := by
  exact Classical.choose_spec (show ∃ xs : List α,
    xs.toFinset = U ∧ xs.Nodup from
    ⟨U.toList, by simp, Finset.nodup_toList _⟩)

end V2E14
