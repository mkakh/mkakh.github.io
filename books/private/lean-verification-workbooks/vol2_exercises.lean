import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.2。各 namespace は独立。検証環境は README.txt を参照。

-- 01　補題を探す：リスト連結と所属
namespace V2E01

theorem mem_append_iff {α : Type} (a : α) (xs ys : List α) :
    a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys := by
  sorry

end V2E01

-- 02　リストの要素と map
namespace V2E02

theorem map_witness {α β : Type} (f : α → β) (xs : List α) (y : β)
    (hy : y ∈ xs.map f) : ∃ x ∈ xs, f x = y := by
  sorry

end V2E02

-- 03　集合は述語：包含と合成
namespace V2E03

theorem subset_chain {α : Type} (A B C : Set α)
    (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  sorry

end V2E03

-- 04　集合の外延性
namespace V2E04

theorem inter_union {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  sorry

end V2E04

-- 05　訪問済み集合は増える
namespace V2E05

theorem insert_mono {α : Type} (V W : Set α) (x : α)
    (h : V ⊆ W) : insert x V ⊆ insert x W := by
  sorry

end V2E05

-- 06　像と逆像
namespace V2E06

theorem image_preimage_subset {α β : Type} (f : α → β) (B : Set β) :
    f '' (f ⁻¹' B) ⊆ B := by
  sorry

end V2E06

-- 07　有限集合：filter の仕様
namespace V2E07

theorem filtered_mem {α : Type} (U : Finset α)
    (P : α → Prop) [DecidablePred P] (x : α) :
    x ∈ U.filter P ↔ x ∈ U ∧ P x := by
  sorry

end V2E07

-- 08　Set と Finset を接続する
namespace V2E08

theorem restrict_set {α : Type} (U : Finset α) (V : Set α) :
    ∃ W : Finset α, ∀ x, x ∈ W ↔ x ∈ U ∧ x ∈ V := by
  sorry

end V2E08

-- 09　有限型全体を列挙する
namespace V2E09

theorem enumerate_all {α : Type} [Fintype α] :
    ∃ U : Finset α, ∀ x : α, x ∈ U := by
  sorry

end V2E09

-- 10　包含から濃度の比較へ
namespace V2E10

theorem card_mono {α : Type} (A B : Finset α)
    (h : A ⊆ B) : A.card ≤ B.card := by
  sorry

end V2E10

-- 11　差集合と単調性の反転
namespace V2E11

theorem remaining_antitone {α : Type} [DecidableEq α]
    (U V W : Finset α) (h : V ⊆ W) : U \ W ⊆ U \ V := by
  sorry

end V2E11

-- 12　リストから有限集合へ
namespace V2E12

theorem toFinset_append_eq {α : Type} [DecidableEq α]
    (xs ys : List α) : (xs ++ ys).toFinset = xs.toFinset ∪ ys.toFinset := by
  sorry

end V2E12

-- 13　有限遷移集合から後続を抽出する
namespace V2E13

theorem dest_support {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (E : Finset (Q × A × Q)) (c : Q) (e : A × Q)
    (h : e ∈ (E.filter (fun t => t.1 = c)).image (fun t => t.2)) :
    e.2 ∈ E.image (fun t => t.2.2) := by
  sorry

end V2E13

-- 14　有限集合のリスト化と選択
namespace V2E14

noncomputable def enumerate {α : Type} [DecidableEq α] (U : Finset α) : List α :=
  Classical.choose (show ∃ xs : List α, xs.toFinset = U ∧ xs.Nodup from
    ⟨U.toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

theorem enumerate_spec {α : Type} [DecidableEq α] (U : Finset α) :
    (enumerate U).toFinset = U ∧ (enumerate U).Nodup := by
  sorry

end V2E14
