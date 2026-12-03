import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Monad
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Tauto

-- Vol.5 partial_fixpoint による DFS の形式検証
-- Lean 4.36.0・固定版 Mathlib 対応。各 namespace は独立。全解答をコンパイル確認済み。

-- partial_fixpoint の停止分岐
namespace V5E01

def follow (next : Nat → Nat) (stop : Nat → Bool) (n : Nat) : Option Nat :=
  if stop n then some n else follow next stop (next n)
partial_fixpoint

theorem follow_stop (next : Nat → Nat) (stop : Nat → Bool) (n : Nat)
    (h : stop n = true) : follow next stop n = some n := by
  rw [follow.eq_1]
  simp [h]

end V5E01

-- partial_fixpoint の全域性を別途証明
namespace V5E02

def follow (next : Nat → Nat) (stop : Nat → Bool) (n : Nat) : Option Nat :=
  if stop n then some n else follow next stop (next n)
partial_fixpoint

theorem follow_total (next : Nat → Nat) (stop : Nat → Bool)
    (dec : ∀ n, stop n = false → next n < n) (n : Nat) :
    ∃ r, follow next stop n = some r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases h : stop n with
    | false =>
      obtain ⟨r, hr⟩ := ih (next n) (dec n h)
      refine ⟨r, ?_⟩
      rw [follow.eq_1]
      simpa [h] using hr
    | true =>
      refine ⟨n, ?_⟩
      rw [follow.eq_1]
      simp [h]

end V5E02

-- 外側の強い帰納法と内側の fold を接続
namespace V5E03

theorem children_total {Q : Type} [DecidableEq Q]
    (rank : Q → Nat) (call : Q → Finset Q → Option (Finset Q))
    (n : Nat) (children : List Q)
    (IH : ∀ q, rank q < n → ∀ V, ∃ W, call q V = some W ∧ V ⊆ W)
    (small : ∀ q ∈ children, rank q < n) (V : Finset Q) :
    ∃ W, children.foldlM (fun seen q => call q seen) V = some W ∧ V ⊆ W := by
  induction children generalizing V with
  | nil => exact ⟨V, rfl, by intro x hx; exact hx⟩
  | cons q qs ih =>
    obtain ⟨W, hcall, hVW⟩ := IH q (small q (by simp)) V
    have htail : ∀ x ∈ qs, rank x < n := by
      intro x hx
      exact small x (by simp [hx])
    have rest : ∃ R, qs.foldlM (fun seen q => call q seen) W = some R ∧ W ⊆ R := by
      apply ih; assumption
    obtain ⟨R, hrest, hWR⟩ := rest
    refine ⟨R, ?_, by intro x hx; exact hWR (hVW hx)⟩
    simpa [List.foldlM_cons, hcall] using hrest

end V5E03

-- 更新された visited に依存する再帰呼出し
namespace V5E04

noncomputable def step {Q : Type} (call : Q → Set Q → Option (Set Q))
    (W : Set Q) (q : Q) : Option (Set Q) := by
  classical
  exact if q ∉ W then call q W else some W

theorem dynamic_children {Q : Type} (B : Set Q) (children : List Q)
    (call : Q → Set Q → Option (Set Q)) (rank : Q → Set Q → Nat) (n : Nat)
    (IH : ∀ q W, rank q W < n → ∃ R, call q W = some R ∧ W ⊆ R)
    (small : ∀ q ∈ children, ∀ W, B ⊆ W → q ∉ W → rank q W < n)
    (V : Set Q) (hV : B ⊆ V) :
    ∃ R, children.foldlM (step call) V = some R ∧ B ⊆ R := by
  classical
  induction children generalizing V with
  | nil => exact ⟨V, rfl, hV⟩
  | cons q qs ih =>
    have hstep : ∃ W, step call V q = some W ∧ B ⊆ W := by
      by_cases fresh : q ∉ V
      · obtain ⟨W, hw, hg⟩ := IH q V (small q List.mem_cons_self V hV fresh)
        exact ⟨W, by simpa [step, fresh] using hw, hV.trans hg⟩
      · exact ⟨V, by simp [step, fresh], hV⟩
    obtain ⟨W, hw, hBW⟩ := hstep
    have tailSmall : ∀ x ∈ qs, ∀ T, B ⊆ T → x ∉ T → rank x T < n := by
      intro x hx T hBT hf
      exact small x (List.mem_cons_of_mem q hx) T hBT hf
    obtain ⟨R, hr, hBR⟩ := ih tailSmall W hBW
    exact ⟨R, by simpa [List.foldlM_cons, hw] using hr, hBR⟩

end V5E04

-- 外側の IH を各 DFS ステップに適用する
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
  · obtain ⟨t, ht, hg⟩ := IH e.2 (tr ++ [e.1]) r.1 r.2 (small fresh)
    have keeps : B ⊆ t.1 := hb.trans ((Set.subset_insert _ _).trans hg)
    exact ⟨t, by simpa [step, fresh] using ht, keeps⟩
  · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp [step, fresh], hb⟩

end V5E05

-- 総合課題：DFS の全域性と visited の保存
namespace V5E06

/-- 有限遷移系。探索の全域性に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)


variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := Classical.typeDecidableEq Q
noncomputable local instance : DecidableEq A := Classical.typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  classical
  exact (M.trans.filter (fun t => t.1 = current)).image (fun t => (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  classical
  exact Classical.choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
全域性の証明と成功結果の取り出しは、以下で別に扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (fun (visited, output) (act, dest) =>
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
  classical
  exact M.trans.image (fun t => t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : Nat := by
  classical
  exact ((support M).filter (fun q => q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  classical
  exact Classical.choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  classical
  have hs : e ∈ succ M c := by
    rw [← (nexts_spec M c).1]
    exact List.mem_toFinset.mpr h
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
  have ht' : t ∈ M.trans := (Finset.mem_filter.mp ht).1
  exact Finset.mem_image.mpr ⟨t, ht', congrArg Prod.snd he⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  classical
  let S := (support M).filter (fun q => q ∉ insert c V)
  let T := (support M).filter (fun q => q ∉ insert d W)
  have hsub : T ⊆ S := by
    have implication : ∀ q ∈ support M, q ∉ insert d W → q ∉ insert c V := by
      intro q _hq hnotChild hparent
      exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
    exact Finset.monotone_filter_right (support M) implication
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, fun h => fresh (hg h)⟩
  have hdT : d ∉ T := by simp [T]
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  have hproper : T ⊂ S := (Finset.ssubset_iff_of_subset hsub).mpr ⟨d, hdS, hdT⟩
  show T.card < S.card
  exact Finset.card_lt_card hproper

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, hstep, ht⟩ := step x (List.mem_cons_self) s hs
    have tailStep : ∀ y ∈ xs, ∀ u, P u → ∃ v, f u y = some v ∧ P v := by
      intro y hy u hu
      exact step y (List.mem_cons_of_mem x hy) u hu
    obtain ⟨u, htail, hu⟩ := ih tailStep t ht
    have hfold : (x :: xs).foldlM f s = some u := by
      simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    exact ⟨u, hfold, hu⟩

end Internal

theorem search_total (M : lts Q A) (current : Q) (trace : List A)
    (V : Set Q) (out : List (List A)) :
    ∃ r, search M current trace V out = some r ∧ insert current V ⊆ r.1 := by
  have byMeasure : ∀ n c tr W o, Internal.remaining M c W = n →
      ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c tr W o hmeasure
      let base := insert c W
      let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := fun r e =>
        if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
        else pure (r.1, r.2 ++ [tr ++ [e.1]])
      have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
          base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
        intro e he r hbase
        by_cases fresh : e.2 ∉ r.1
        · have smaller : Internal.remaining M e.2 r.1 < n := by
            calc
              Internal.remaining M e.2 r.1 < Internal.remaining M c W :=
                Internal.remaining_lt M c e.2 W r.1 hbase
                  (Internal.dest_support M c e he) fresh
              _ = n := hmeasure
          obtain ⟨t, ht, hgrows⟩ :=
            ih (Internal.remaining M e.2 r.1) smaller e.2 (tr ++ [e.1]) r.1 r.2 rfl
          have keeps : base ⊆ t.1 := hbase.trans ((Set.subset_insert _ _).trans hgrows)
          exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht, keeps⟩
        · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
      obtain ⟨r, hr, hgrows⟩ := Internal.foldlM_total step (nexts M c)
        (fun r => base ⊆ r.1) preserves (base, o) (Set.Subset.refl base)
      exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
  exact byMeasure (Internal.remaining M current V) current trace V out rfl

end V5E06

-- 成功結果の取り出しと foldlM の純粋化
namespace V5E07

noncomputable def result {S X : Type} (f : S → X → Option S)
    (total : ∀ s x, ∃ t, f s x = some t) (s : S) (x : X) : S :=
  Classical.choose (total s x)

theorem pure_fold {S X : Type} (f : S → X → Option S)
    (total : ∀ s x, ∃ t, f s x = some t) (xs : List X) (s : S) :
    xs.foldlM f s = some (xs.foldl (result f total) s) := by
  have each : f = fun s x => (pure (result f total s x) : Option S) := by
    funext s x
    exact Classical.choose_spec (total s x)
  calc
    xs.foldlM f s = xs.foldlM (fun t x => pure (result f total t x)) s := by
      exact congrArg (fun g => xs.foldlM g s) each
    _ = some (xs.foldl (result f total) s) := List.foldlM_pure

end V5E07

-- 総合課題：成功結果から純粋な再帰方程式を導く
namespace V5E08

/-- 有限遷移系。探索の全域性に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)


variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := Classical.typeDecidableEq Q
noncomputable local instance : DecidableEq A := Classical.typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  classical
  exact (M.trans.filter (fun t => t.1 = current)).image (fun t => (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  classical
  exact Classical.choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
全域性の証明と成功結果の取り出しは、以下で別に扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (fun (visited, output) (act, dest) =>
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
  classical
  exact M.trans.image (fun t => t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : Nat := by
  classical
  exact ((support M).filter (fun q => q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  classical
  exact Classical.choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  classical
  have hs : e ∈ succ M c := by
    rw [← (nexts_spec M c).1]
    exact List.mem_toFinset.mpr h
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
  have ht' : t ∈ M.trans := (Finset.mem_filter.mp ht).1
  exact Finset.mem_image.mpr ⟨t, ht', congrArg Prod.snd he⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  classical
  let S := (support M).filter (fun q => q ∉ insert c V)
  let T := (support M).filter (fun q => q ∉ insert d W)
  have hsub : T ⊆ S := by
    have implication : ∀ q ∈ support M, q ∉ insert d W → q ∉ insert c V := by
      intro q _hq hnotChild hparent
      exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
    exact Finset.monotone_filter_right (support M) implication
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, fun h => fresh (hg h)⟩
  have hdT : d ∉ T := by simp [T]
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  have hproper : T ⊂ S := (Finset.ssubset_iff_of_subset hsub).mpr ⟨d, hdS, hdT⟩
  show T.card < S.card
  exact Finset.card_lt_card hproper

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, hstep, ht⟩ := step x (List.mem_cons_self) s hs
    have tailStep : ∀ y ∈ xs, ∀ u, P u → ∃ v, f u y = some v ∧ P v := by
      intro y hy u hu
      exact step y (List.mem_cons_of_mem x hy) u hu
    obtain ⟨u, htail, hu⟩ := ih tailStep t ht
    have hfold : (x :: xs).foldlM f s = some u := by
      simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    exact ⟨u, hfold, hu⟩

end Internal

theorem search_total (M : lts Q A) (current : Q) (trace : List A)
    (V : Set Q) (out : List (List A)) :
    ∃ r, search M current trace V out = some r ∧ insert current V ⊆ r.1 := by
  have byMeasure : ∀ n c tr W o, Internal.remaining M c W = n →
      ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c tr W o hmeasure
      let base := insert c W
      let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := fun r e =>
        if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
        else pure (r.1, r.2 ++ [tr ++ [e.1]])
      have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
          base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
        intro e he r hbase
        by_cases fresh : e.2 ∉ r.1
        · have smaller : Internal.remaining M e.2 r.1 < n := by
            calc
              Internal.remaining M e.2 r.1 < Internal.remaining M c W :=
                Internal.remaining_lt M c e.2 W r.1 hbase
                  (Internal.dest_support M c e he) fresh
              _ = n := hmeasure
          obtain ⟨t, ht, hgrows⟩ :=
            ih (Internal.remaining M e.2 r.1) smaller e.2 (tr ++ [e.1]) r.1 r.2 rfl
          have keeps : base ⊆ t.1 := hbase.trans ((Set.subset_insert _ _).trans hgrows)
          exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht, keeps⟩
        · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
      obtain ⟨r, hr, hgrows⟩ := Internal.foldlM_total step (nexts M c)
        (fun r => base ⊆ r.1) preserves (base, o) (Set.Subset.refl base)
      exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
  exact byMeasure (Internal.remaining M current V) current trace V out rfl

/-- 全域性の証明の後でのみ Option から取り出す。既定値は使わない。 -/
noncomputable def search_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) : dfs_state Q A :=
  Classical.choose (search_total M c tr V out)

theorem search_eq_some_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    search M c tr V out = some (search_result M c tr V out) :=
  (Classical.choose_spec (search_total M c tr V out)).1

theorem search_result_grows (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    insert c V ⊆ (search_result M c tr V out).1 :=
  (Classical.choose_spec (search_total M c tr V out)).2

theorem search_result_eq (M : lts Q A) (c : Q) (trace : List A)
    (V : Set Q) (out : List (List A)) :
    search_result M c trace V out =
      (nexts M c).foldl (fun r e =>
        if e.2 ∉ r.1 then search_result M e.2 (trace ++ [e.1]) r.1 r.2
        else (r.1, r.2 ++ [trace ++ [e.1]])) (insert c V, out) := by
  let step : dfs_state Q A → A × Q → dfs_state Q A := fun r e =>
    if e.2 ∉ r.1 then search_result M e.2 (trace ++ [e.1]) r.1 r.2
    else (r.1, r.2 ++ [trace ++ [e.1]])
  have each : (fun (r : dfs_state Q A) (e : A × Q) =>
      if e.2 ∉ r.1 then search M e.2 (trace ++ [e.1]) r.1 r.2
      else pure (r.1, r.2 ++ [trace ++ [e.1]])) =
      (fun r e => (pure (step r e) : Option (dfs_state Q A))) := by
    funext r e
    by_cases fresh : e.2 ∉ r.1
    · simp only [ite_eq_left fresh, step, search_eq_some_result, Option.pure_def]
    · simp only [ite_eq_right fresh, step]
  have lifted : some (search_result M c trace V out) =
      some ((nexts M c).foldl step (insert c V, out)) := by
    calc
      some (search_result M c trace V out) = search M c trace V out :=
        (search_eq_some_result M c trace V out).symm
      _ = (nexts M c).foldlM (fun r e => pure (step r e)) (insert c V, out) := by
        rw [search.eq_1, each]
      _ = some ((nexts M c).foldl step (insert c V, out)) := List.foldlM_pure
  exact Option.some.inj lifted

end V5E08

-- 総合課題：初期状態からの dfs も成功する
namespace V5E09

/-- 有限遷移系。探索の全域性に well_formed を仮定しない。 -/
structure lts (Q A : Type) where
  states : Finset Q
  actions : Finset A
  trans : Finset (Q × A × Q)
  initial : Q

/-- 訪問済み集合と、順序を保つトレース出力。 -/
abbrev dfs_state (Q A : Type) := Set Q × List (List A)


variable {Q A : Type}

open Classical
noncomputable local instance : DecidableEq Q := Classical.typeDecidableEq Q
noncomputable local instance : DecidableEq A := Classical.typeDecidableEq A
attribute [local instance] propDecidable

noncomputable def well_formed (M : lts Q A) : Prop :=
  M.initial ∈ M.states ∧ ∀ s a d, (s, a, d) ∈ M.trans →
    s ∈ M.states ∧ a ∈ M.actions ∧ d ∈ M.states

noncomputable def succ (M : lts Q A) (current : Q) : Finset (A × Q) := by
  classical
  exact (M.trans.filter (fun t => t.1 = current)).image (fun t => (t.2.1, t.2.2))

noncomputable def nexts (M : lts Q A) (current : Q) : List (A × Q) := by
  classical
  exact Classical.choose (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

/-! ## 探索アルゴリズム
入口で current を訪問済みにし、後続を左から順に処理する。
全域性の証明と成功結果の取り出しは、以下で別に扱う。 -/
noncomputable def search (M : lts Q A) (current : Q)
    (trace : List A) (visited : Set Q) (output : List (List A)) : Option (dfs_state Q A) :=
  let nexts := nexts M current
  nexts.foldlM
    (fun (visited, output) (act, dest) =>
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
  classical
  exact M.trans.image (fun t => t.2.2)

noncomputable def remaining (M : lts Q A) (current : Q) (V : Set Q) : Nat := by
  classical
  exact ((support M).filter (fun q => q ∉ insert current V)).card

theorem nexts_spec (M : lts Q A) (current : Q) :
    (nexts M current).toFinset = succ M current ∧ (nexts M current).Nodup := by
  classical
  exact Classical.choose_spec (show ∃ xs : List (A × Q),
    xs.toFinset = succ M current ∧ xs.Nodup from
    ⟨(succ M current).toList, by simp, Finset.nodup_toList _⟩)

theorem dest_support (M : lts Q A) (c : Q) (e : A × Q)
    (h : e ∈ nexts M c) : e.2 ∈ support M := by
  classical
  have hs : e ∈ succ M c := by
    rw [← (nexts_spec M c).1]
    exact List.mem_toFinset.mpr h
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
  have ht' : t ∈ M.trans := (Finset.mem_filter.mp ht).1
  exact Finset.mem_image.mpr ⟨t, ht', congrArg Prod.snd he⟩

theorem remaining_lt (M : lts Q A) (c d : Q) (V W : Set Q)
    (hg : insert c V ⊆ W) (hd : d ∈ support M) (fresh : d ∉ W) :
    remaining M d W < remaining M c V := by
  classical
  let S := (support M).filter (fun q => q ∉ insert c V)
  let T := (support M).filter (fun q => q ∉ insert d W)
  have hsub : T ⊆ S := by
    have implication : ∀ q ∈ support M, q ∉ insert d W → q ∉ insert c V := by
      intro q _hq hnotChild hparent
      exact hnotChild (Set.mem_insert_of_mem d (hg hparent))
    exact Finset.monotone_filter_right (support M) implication
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, fun h => fresh (hg h)⟩
  have hdT : d ∉ T := by simp [T]
  -- 包含だけでなく、新しい訪問先 d が確実に一つ消える。
  have hproper : T ⊂ S := (Finset.ssubset_iff_of_subset hsub).mpr ⟨d, hdS, hdT⟩
  show T.card < S.card
  exact Finset.card_lt_card hproper

-- 有限リスト上の全域性＋不変量。再帰の深さを制限する補助関数ではない。
theorem foldlM_total {X S : Type} (f : S → X → Option S)
    (xs : List X) (P : S → Prop)
    (step : ∀ x ∈ xs, ∀ s, P s → ∃ t, f s x = some t ∧ P t)
    (s : S) (hs : P s) : ∃ t, xs.foldlM f s = some t ∧ P t := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x xs ih =>
    obtain ⟨t, hstep, ht⟩ := step x (List.mem_cons_self) s hs
    have tailStep : ∀ y ∈ xs, ∀ u, P u → ∃ v, f u y = some v ∧ P v := by
      intro y hy u hu
      exact step y (List.mem_cons_of_mem x hy) u hu
    obtain ⟨u, htail, hu⟩ := ih tailStep t ht
    have hfold : (x :: xs).foldlM f s = some u := by
      simp only [List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some, htail]
    exact ⟨u, hfold, hu⟩

end Internal

theorem search_total (M : lts Q A) (current : Q) (trace : List A)
    (V : Set Q) (out : List (List A)) :
    ∃ r, search M current trace V out = some r ∧ insert current V ⊆ r.1 := by
  have byMeasure : ∀ n c tr W o, Internal.remaining M c W = n →
      ∃ r, search M c tr W o = some r ∧ insert c W ⊆ r.1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c tr W o hmeasure
      let base := insert c W
      let step : dfs_state Q A → A × Q → Option (dfs_state Q A) := fun r e =>
        if e.2 ∉ r.1 then search M e.2 (tr ++ [e.1]) r.1 r.2
        else pure (r.1, r.2 ++ [tr ++ [e.1]])
      have preserves : ∀ e ∈ nexts M c, ∀ r : dfs_state Q A,
          base ⊆ r.1 → ∃ t, step r e = some t ∧ base ⊆ t.1 := by
        intro e he r hbase
        by_cases fresh : e.2 ∉ r.1
        · have smaller : Internal.remaining M e.2 r.1 < n := by
            calc
              Internal.remaining M e.2 r.1 < Internal.remaining M c W :=
                Internal.remaining_lt M c e.2 W r.1 hbase
                  (Internal.dest_support M c e he) fresh
              _ = n := hmeasure
          obtain ⟨t, ht, hgrows⟩ :=
            ih (Internal.remaining M e.2 r.1) smaller e.2 (tr ++ [e.1]) r.1 r.2 rfl
          have keeps : base ⊆ t.1 := hbase.trans ((Set.subset_insert _ _).trans hgrows)
          exact ⟨t, by simpa only [step, ite_eq_left fresh] using ht, keeps⟩
        · exact ⟨(r.1, r.2 ++ [tr ++ [e.1]]), by simp only [step, ite_eq_right fresh]; rfl, hbase⟩
      obtain ⟨r, hr, hgrows⟩ := Internal.foldlM_total step (nexts M c)
        (fun r => base ⊆ r.1) preserves (base, o) (Set.Subset.refl base)
      exact ⟨r, (search.eq_1 M c tr W o).trans hr, hgrows⟩
  exact byMeasure (Internal.remaining M current V) current trace V out rfl

namespace Verification

/-- 全域性の証明の後でのみ Option から取り出す。既定値は使わない。 -/
noncomputable def search_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) : dfs_state Q A :=
  Classical.choose (search_total M c tr V out)

theorem search_eq_some_result (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    search M c tr V out = some (search_result M c tr V out) :=
  (Classical.choose_spec (search_total M c tr V out)).1

theorem search_result_grows (M : lts Q A) (c : Q) (tr : List A)
    (V : Set Q) (out : List (List A)) :
    insert c V ⊆ (search_result M c tr V out).1 :=
  (Classical.choose_spec (search_total M c tr V out)).2

end Verification

theorem dfs_eq_some (M : lts Q A) :
    dfs M = some (Verification.search_result M M.initial [] ∅ []).2 := by
  simp only [dfs, Verification.search_eq_some_result, Option.bind_eq_bind,
    Option.bind_some, pure]

end V5E09
