import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.5。各 namespace は独立。検証環境は README.txt を参照。

-- 01　partial_fixpoint の停止分岐
namespace V5E01

def follow (next : Nat → Nat) (stop : Nat → Bool) (n : Nat) : Option Nat :=
  if stop n then some n else follow next stop (next n)
partial_fixpoint

theorem follow_stop (next : Nat → Nat) (stop : Nat → Bool) (n : Nat)
    (h : stop n = true) : follow next stop n = some n := by
  rw [follow.eq_1]
  simp [h]

end V5E01

-- 02　partial_fixpoint の全域性：再帰的な定理証明
namespace V5E02

def follow (next : Nat → Nat) (stop : Nat → Bool) (n : Nat) : Option Nat :=
  if stop n then some n else follow next stop (next n)
partial_fixpoint

theorem follow_total (next : Nat → Nat) (stop : Nat → Bool)
    (dec : ∀ n, stop n = false → next n < n) (n : Nat) :
    ∃ r, follow next stop n = some r := by
  cases h : stop n with
  | false =>
    rcases follow_total next stop dec (next n) with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [follow.eq_1]
    simpa [h] using hr
  | true =>
    refine ⟨n, ?_⟩
    rw [follow.eq_1]
    simp [h]
termination_by n
decreasing_by
  exact dec n h

end V5E02

-- 03　有限集合の濃度を使った再帰的な定理証明
namespace V5E03

theorem finite_rule {Q : Type} [DecidableEq Q] (P : Finset Q → Prop)
    (step : ∀ U : Finset Q, (∀ x ∈ U, P (U.erase x)) → P U)
    (U : Finset Q) : P U := by
  apply step U
  intro x hx
  exact finite_rule P step (U.erase x)
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hx

end V5E03

-- 04　更新された visited に依存する再帰呼出し
namespace V5E04

noncomputable def step {Q : Type} (call : Q → Set Q → Option (Set Q))
    (W : Set Q) (q : Q) : Option (Set Q) := by
  classical
  exact if q ∉ W then call q W else some W

theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    rcases step x List.mem_cons_self s hs with ⟨t, hstep, ht⟩
    rcases ih (λ y hy u hu ↦ step y (List.mem_cons_of_mem x hy) u hu) t ht with
      ⟨u, htail, hu⟩
    exists u
    constructor
    · simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    · exact hu

theorem dynamic_children {Q : Type} (B : Set Q) (children : List Q)
    (call : Q → Set Q → Option (Set Q)) (rank : Q → Set Q → Nat) (n : Nat)
    (IH : ∀ q W, rank q W < n → ∃ R, call q W = some R ∧ W ⊆ R)
    (small : ∀ q ∈ children, ∀ W, B ⊆ W → q ∉ W → rank q W < n)
    (V : Set Q) (hV : B ⊆ V) :
    ∃ R, children.foldlM (step call) V = some R ∧ B ⊆ R := by
  classical
  apply foldlM_total (step call) children (fun W => B ⊆ W) ?_ V hV
  intro q hq W hBW
  by_cases fresh : q ∉ W
  · rcases IH q W (small q hq W hBW fresh) with ⟨R, hr, hg⟩
    exact ⟨R, by simpa only [step, ite_eq_left fresh] using hr, hBW.trans hg⟩
  · exact ⟨W, by simp only [step, ite_eq_right fresh], hBW⟩

end V5E04

-- 05　外側の IH を各 DFS ステップに適用する
namespace V5E05

noncomputable def step {Q A : Type}
    (call : Q → List A → Set Q → List (List A) → Option (Set Q × List (List A)))
    (tr : List A) (r : Set Q × List (List A)) (e : A × Q) :
    Option (Set Q × List (List A)) := by
  classical
  exact if e.2 ∉ r.1 then call e.2 (tr ++ [e.1]) r.1 r.2
    else some (r.1, r.2 ++ [tr ++ [e.1]])

theorem step_preserves {Q A : Type} (B : Set Q) (tr : List A)
    (call : Q → List A → Set Q → List (List A) → Option (Set Q × List (List A)))
    (rank : Q → Set Q → Nat) (n : Nat)
    (IH : ∀ d w V out, rank d V < n →
      ∃ t, call d w V out = some t ∧ insert d V ⊆ t.1)
    (e : A × Q) (r : Set Q × List (List A)) (hb : B ⊆ r.1)
    (small : e.2 ∉ r.1 → rank e.2 r.1 < n) :
    ∃ t, step call tr r e = some t ∧ B ⊆ t.1 := by
  classical
  by_cases fresh : e.2 ∉ r.1
  · rcases IH e.2 (tr ++ [e.1]) r.1 r.2 (small fresh) with ⟨t, ht, hg⟩
    have keeps : B ⊆ t.1 := hb.trans ((Set.subset_insert _ _).trans hg)
    exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht, keeps⟩
  · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh], hb⟩

end V5E05

-- 06　総合課題：元の DFS の全域性と visited の保存
namespace V5E06

/-- 有限遷移系。全域性の証明に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)

namespace lts

variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := typeDecidableEq Q
noncomputable local instance : DecidableEq A := typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  exact (M.trans.filter (λ t ↦ t.1 = current)).image (λ t ↦ (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  exact choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
停止性の証明と成功結果の取り出しは、定義とは別の定理として扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (λ (visited, output) (act, dest) ↦
      if dest ∉ visited then
        search M dest (trace ++ [act]) visited output
      else
        pure (visited, output ++ [trace ++ [act]]))
    (insert current visited, output)
partial_fixpoint

/-- 初期状態から探索し、トレース出力を返す。 -/
noncomputable def dfs (M : lts Q A) : Option (List (List A)) := do
  let (_, output) ← search M M.initial [] ∅ []
  pure output

namespace Internal

-- The finite support depends only on transitions, not on well_formed.
noncomputable def support (M : lts Q A) : Finset Q := by
  exact M.trans.image (λ t ↦ t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : ℕ := by
  exact ((support M).filter (λ q ↦ q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  exact choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  rw [← List.mem_toFinset, (nexts_spec M c).1] at h
  rcases Finset.mem_image.mp h with ⟨t, ht, rfl⟩
  exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  let S := (support M).filter (λ q ↦ q ∉ insert c V)
  let T := (support M).filter (λ q ↦ q ∉ insert d W)
  have hsub : T ⊆ S := by
    apply Finset.monotone_filter_right
    intro q _hq hnotChild hparent
    exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  show T.card < S.card
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exists d
  constructor
  · exact Finset.mem_filter.mpr ⟨hd, λ h ↦ fresh (hg h)⟩
  · simp only [T, Finset.mem_filter, Set.mem_insert_iff, true_or, not_true_eq_false,
      and_false, not_false_eq_true]

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    rcases step x List.mem_cons_self s hs with ⟨t, hstep, ht⟩
    rcases ih (λ y hy u hu ↦ step y (List.mem_cons_of_mem x hy) u hu) t ht with
      ⟨u, htail, hu⟩
    exists u
    constructor
    · simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    · exact hu

end Internal

/-- 全入力で SOME が存在し、入口で付けた印を失わない。 -/
theorem search_total (M : lts Q A) (c : Q) (tr : List A)
    (W : Set Q) (o : List (List A)) :
    ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
  let base := insert c W
  let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := λ r e ↦
    if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
    else pure (r.1, r.2 ++ [tr ++ [e.1]])
  have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
      base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
    intro e he r hbase
    by_cases fresh : e.2 ∉ r.1
    · rcases search_total M e.2 (tr ++ [e.1]) r.1 r.2 with ⟨t, ht, hgrows⟩
      exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht,
        hbase.trans ((Set.subset_insert _ _).trans hgrows)⟩
    · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
  rcases Internal.foldlM_total step (nexts M c)
    (λ r ↦ base ⊆ r.1) preserves (base, o) (Set.Subset.refl base) with ⟨r, hr, hgrows⟩
  exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
termination_by Internal.remaining M c W
decreasing_by
  exact Internal.remaining_lt M c e.2 W r.1 hbase
    (Internal.dest_support M c e he) fresh

end lts

end V5E06

-- 07　成功結果の取り出しと foldlM の純粋化
namespace V5E07

noncomputable def result {S X : Type} (f : S → X → Option S)
    (total : ∀ s x, ∃ t, f s x = some t) (s : S) (x : X) : S :=
  Classical.choose (total s x)

theorem pure_fold {S X : Type} (f : S → X → Option S)
    (total : ∀ s x, ∃ t, f s x = some t) (xs : List X) (s : S) :
    xs.foldlM f s = some (xs.foldl (result f total) s) := by
  let step := result f total
  change xs.foldlM f s = some (xs.foldl step s)
  have each : f = (fun t x => (pure (step t x) : Option S)) := by
    funext t x
    exact Classical.choose_spec (total t x)
  rw [each]
  exact List.foldlM_pure

end V5E07

-- 08　総合課題：成功結果から純粋な再帰方程式を導く
namespace V5E08

/-- 有限遷移系。全域性の証明に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)

namespace lts

variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := typeDecidableEq Q
noncomputable local instance : DecidableEq A := typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  exact (M.trans.filter (λ t ↦ t.1 = current)).image (λ t ↦ (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  exact choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
停止性の証明と成功結果の取り出しは、定義とは別の定理として扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (λ (visited, output) (act, dest) ↦
      if dest ∉ visited then
        search M dest (trace ++ [act]) visited output
      else
        pure (visited, output ++ [trace ++ [act]]))
    (insert current visited, output)
partial_fixpoint

/-- 初期状態から探索し、トレース出力を返す。 -/
noncomputable def dfs (M : lts Q A) : Option (List (List A)) := do
  let (_, output) ← search M M.initial [] ∅ []
  pure output

namespace Internal

-- The finite support depends only on transitions, not on well_formed.
noncomputable def support (M : lts Q A) : Finset Q := by
  exact M.trans.image (λ t ↦ t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : ℕ := by
  exact ((support M).filter (λ q ↦ q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  exact choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  rw [← List.mem_toFinset, (nexts_spec M c).1] at h
  rcases Finset.mem_image.mp h with ⟨t, ht, rfl⟩
  exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  let S := (support M).filter (λ q ↦ q ∉ insert c V)
  let T := (support M).filter (λ q ↦ q ∉ insert d W)
  have hsub : T ⊆ S := by
    apply Finset.monotone_filter_right
    intro q _hq hnotChild hparent
    exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  show T.card < S.card
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exists d
  constructor
  · exact Finset.mem_filter.mpr ⟨hd, λ h ↦ fresh (hg h)⟩
  · simp only [T, Finset.mem_filter, Set.mem_insert_iff, true_or, not_true_eq_false,
      and_false, not_false_eq_true]

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    rcases step x List.mem_cons_self s hs with ⟨t, hstep, ht⟩
    rcases ih (λ y hy u hu ↦ step y (List.mem_cons_of_mem x hy) u hu) t ht with
      ⟨u, htail, hu⟩
    exists u
    constructor
    · simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    · exact hu

end Internal

/-- 全入力で SOME が存在し、入口で付けた印を失わない。 -/
theorem search_total (M : lts Q A) (c : Q) (tr : List A)
    (W : Set Q) (o : List (List A)) :
    ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
  let base := insert c W
  let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := λ r e ↦
    if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
    else pure (r.1, r.2 ++ [tr ++ [e.1]])
  have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
      base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
    intro e he r hbase
    by_cases fresh : e.2 ∉ r.1
    · rcases search_total M e.2 (tr ++ [e.1]) r.1 r.2 with ⟨t, ht, hgrows⟩
      exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht,
        hbase.trans ((Set.subset_insert _ _).trans hgrows)⟩
    · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
  rcases Internal.foldlM_total step (nexts M c)
    (λ r ↦ base ⊆ r.1) preserves (base, o) (Set.Subset.refl base) with ⟨r, hr, hgrows⟩
  exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
termination_by Internal.remaining M c W
decreasing_by
  exact Internal.remaining_lt M c e.2 W r.1 hbase
    (Internal.dest_support M c e he) fresh

namespace Verification

/-- 全域性の証明の後でのみ Option から取り出す。既定値は使わない。 -/
noncomputable def search_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) : dfs_state Q A :=
  choose (search_total M c tr V out)

theorem search_eq_some_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    search M c tr V out = some (search_result M c tr V out) :=
  (choose_spec (search_total M c tr V out)).1

theorem search_result_grows (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    insert c V ⊆ (search_result M c tr V out).1 :=
  (choose_spec (search_total M c tr V out)).2

theorem search_result_eq (M : lts Q A) (c : Q) (trace : List A)
    (V : Set Q) (out : List (List A)) :
    search_result M c trace V out =
      (nexts M c).foldl (λ r e ↦
        if e.2 ∉ r.1 then search_result M e.2 (trace ++ [e.1]) r.1 r.2
        else (r.1, r.2 ++ [trace ++ [e.1]])) (insert c V, out) := by
  let step : dfs_state Q A → A × Q → dfs_state Q A := λ r e ↦
    if e.2 ∉ r.1 then search_result M e.2 (trace ++ [e.1]) r.1 r.2
    else (r.1, r.2 ++ [trace ++ [e.1]])
  have each : (λ (r : dfs_state Q A) (e : A × Q) ↦
      if e.2 ∉ r.1 then search M e.2 (trace ++ [e.1]) r.1 r.2
      else pure (r.1, r.2 ++ [trace ++ [e.1]])) =
      (λ r e ↦ (pure (step r e) : Option (dfs_state Q A))) := by
    funext r e
    by_cases fresh : e.2 ∉ r.1
    · simp only [ite_eq_left fresh, step, search_eq_some_result, Option.pure_def]
    · simp only [ite_eq_right fresh, step]
  apply Option.some.inj
  rw [← search_eq_some_result M c trace V out, search.eq_1, each]
  exact List.foldlM_pure

end Verification

end lts

end V5E08

-- 09　総合課題：成功結果の一意性と dfs の全域性
namespace V5E09

/-- 有限遷移系。全域性の証明に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)

namespace lts

variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := typeDecidableEq Q
noncomputable local instance : DecidableEq A := typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  exact (M.trans.filter (λ t ↦ t.1 = current)).image (λ t ↦ (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  exact choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
停止性の証明と成功結果の取り出しは、定義とは別の定理として扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (λ (visited, output) (act, dest) ↦
      if dest ∉ visited then
        search M dest (trace ++ [act]) visited output
      else
        pure (visited, output ++ [trace ++ [act]]))
    (insert current visited, output)
partial_fixpoint

/-- 初期状態から探索し、トレース出力を返す。 -/
noncomputable def dfs (M : lts Q A) : Option (List (List A)) := do
  let (_, output) ← search M M.initial [] ∅ []
  pure output

namespace Internal

-- The finite support depends only on transitions, not on well_formed.
noncomputable def support (M : lts Q A) : Finset Q := by
  exact M.trans.image (λ t ↦ t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : ℕ := by
  exact ((support M).filter (λ q ↦ q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  exact choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp only [Finset.toList_toFinset], Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  rw [← List.mem_toFinset, (nexts_spec M c).1] at h
  rcases Finset.mem_image.mp h with ⟨t, ht, rfl⟩
  exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  let S := (support M).filter (λ q ↦ q ∉ insert c V)
  let T := (support M).filter (λ q ↦ q ∉ insert d W)
  have hsub : T ⊆ S := by
    apply Finset.monotone_filter_right
    intro q _hq hnotChild hparent
    exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  show T.card < S.card
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exists d
  constructor
  · exact Finset.mem_filter.mpr ⟨hd, λ h ↦ fresh (hg h)⟩
  · simp only [T, Finset.mem_filter, Set.mem_insert_iff, true_or, not_true_eq_false,
      and_false, not_false_eq_true]

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    rcases step x List.mem_cons_self s hs with ⟨t, hstep, ht⟩
    rcases ih (λ y hy u hu ↦ step y (List.mem_cons_of_mem x hy) u hu) t ht with
      ⟨u, htail, hu⟩
    exists u
    constructor
    · simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    · exact hu

end Internal

/-- 全入力で SOME が存在し、入口で付けた印を失わない。 -/
theorem search_total (M : lts Q A) (c : Q) (tr : List A)
    (W : Set Q) (o : List (List A)) :
    ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
  let base := insert c W
  let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := λ r e ↦
    if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
    else pure (r.1, r.2 ++ [tr ++ [e.1]])
  have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
      base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
    intro e he r hbase
    by_cases fresh : e.2 ∉ r.1
    · rcases search_total M e.2 (tr ++ [e.1]) r.1 r.2 with ⟨t, ht, hgrows⟩
      exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht,
        hbase.trans ((Set.subset_insert _ _).trans hgrows)⟩
    · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
  rcases Internal.foldlM_total step (nexts M c)
    (λ r ↦ base ⊆ r.1) preserves (base, o) (Set.Subset.refl base) with ⟨r, hr, hgrows⟩
  exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
termination_by Internal.remaining M c W
decreasing_by
  exact Internal.remaining_lt M c e.2 W r.1 hbase
    (Internal.dest_support M c e he) fresh

namespace Verification

/-- 全域性の証明の後でのみ Option から取り出す。既定値は使わない。 -/
noncomputable def search_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) : dfs_state Q A :=
  choose (search_total M c tr V out)

theorem search_eq_some_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    search M c tr V out = some (search_result M c tr V out) :=
  (choose_spec (search_total M c tr V out)).1

theorem search_result_grows (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    insert c V ⊆ (search_result M c tr V out).1 :=
  (choose_spec (search_total M c tr V out)).2

end Verification

/-- search が返す結果では、入口の印と以前の visited が保持される。 -/
theorem search_grows (M : lts Q A) (current : Q) (trace : List A)
    (visited : Set Q) (output : List (List A)) (r : dfs_state Q A)
    (hr : search M current trace visited output = some r) :
    insert current visited ⊆ r.1 := by
  rcases search_total M current trace visited output with ⟨result, hresult, grows⟩
  rw [Option.some.inj (hresult.symm.trans hr)] at grows
  exact grows

/-- dfs もすべての遷移系で結果を返す。 -/
theorem dfs_eq_some (M : lts Q A) :
    dfs M = some (Verification.search_result M M.initial [] ∅ []).2 := by
  simp only [dfs, Verification.search_eq_some_result, Option.bind_eq_bind,
    Option.bind_some, pure]

end lts

end V5E09
