import Lean

-- Theorem Proving in Lean 4 第7〜10章対応・独自演習

-- Lean 4.36.0 対応。各 namespace は独立。全28問の解答をコンパイル確認済み。


-- 01: タスク状態の列挙型と場合分け (7.1–7.2)

namespace Exercise01

inductive Task where
  | ready
  | running (core : Nat)
  | waiting
  deriving DecidableEq, Repr

def isRunning : Task → Bool
  | .running _ => true
  | _ => false

theorem running_inv (s : Task) (h : isRunning s = true) :
    ∃ c, s = Task.running c := by
  cases s with
  | ready => simp [isRunning] at h
  | running c => exact ⟨c, rfl⟩
  | waiting => simp [isRunning] at h

#eval isRunning (.running 2) -- true
#eval isRunning .waiting     -- false

end Exercise01


-- 02: 遷移関係を帰納的に定義する (7.3, 7.7)

namespace Exercise02

inductive State where
  | R | X | W
inductive Event where
  | dispatch | sleep | wake

inductive Step : State → Event → State → Prop where
  | dispatch : Step .R .dispatch .X
  | sleep : Step .X .sleep .W
  | wake : Step .W .wake .R

theorem run_only {e : Event} {t : State}
    (h : Step .X e t) : t = .W := by
  cases h
  rfl

#check Step.rec
#check Step.dispatch

end Exercise02


-- 03: 到達可能性の推移律 (7.3, 7.6–7.7)

namespace Exercise03

inductive Reach {S : Type} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Reach R s s
  | tail {a b c : S} : Reach R a b → R b c → Reach R a c

theorem reach_trans {S : Type} {R : S → S → Prop}
    {a b c : S} (hab : Reach R a b) (hbc : Reach R b c) :
    Reach R a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hstep ih => exact Reach.tail ih hstep

end Exercise03


-- 04: 不変条件の保存 (7.6–7.7)

namespace Exercise04

inductive Reach {S : Type} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Reach R s s
  | tail {a b c : S} : Reach R a b → R b c → Reach R a c

theorem reach_inv {S : Type} {R : S → S → Prop}
    (Inv : S → Prop)
    (pres : ∀ {s t}, Inv s → R s t → Inv t)
    {a b : S} (ha : Inv a) (h : Reach R a b) : Inv b := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact pres ih hstep

end Exercise04


-- 05: 木の葉の数と構造帰納法 (7.4–7.6)

namespace Exercise05

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

def leaves : Tree → Nat
  | .leaf _ => 1
  | .node l r => leaves l + leaves r

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf n => simp [leaves]
  | node l r ihl ihr =>
    simp only [leaves]
    omega

end Exercise05


-- 06: 長さ付きトレース (7.7–7.8)

namespace Exercise06

inductive Trace : Nat → Type where
  | nil : Trace 0
  | cons {n : Nat} : Nat → Trace n → Trace (n + 1)

def toList : {n : Nat} → Trace n → List Nat
  | _, .nil => []
  | _, .cons x t => x :: toList t

theorem length_ok {n : Nat} (t : Trace n) :
    (toList t).length = n := by
  induction t with
  | nil => rfl
  | @cons n x t ih => simp [toList, ih]

end Exercise06


-- 07: リストの再帰と帰納法の仮定 (8.1–8.3)

namespace Exercise07

def countAcc : List Nat → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => countAcc xs (acc + 1)

theorem count_ok (xs : List Nat) (acc : Nat) :
    countAcc xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [countAcc]
  | cons x xs ih =>
    simp only [countAcc, List.length_cons, ih]
    omega

end Exercise07


-- 08: 局所再帰で総和を計算する (8.4)

namespace Exercise08

def sumList (xs : List Nat) : Nat :=
  let rec loop : List Nat → Nat → Nat
    | [], acc => acc
    | x :: xs, acc => loop xs (acc + x)
  loop xs 0

def sumListWhere (xs : List Nat) : Nat :=
  loop xs 0
where
  loop : List Nat → Nat → Nat
    | [], acc => acc
    | x :: xs, acc => loop xs (acc + x)

#check @sumList.loop
#check @sumListWhere.loop
#eval sumList [1, 2, 3] -- 6
#eval sumListWhere [1, 2, 3] -- 6

end Exercise08


-- 09: 局所再帰を使った証明 (8.4)

namespace Exercise09

def sumList (xs : List Nat) : Nat :=
  loop xs 0
where
  loop : List Nat → Nat → Nat
    | [], acc => acc
    | x :: xs, acc => loop xs (acc + x)

theorem sum_ok (xs : List Nat) : sumList xs = xs.sum := by
  unfold sumList
  simpa using loop_ok xs 0
where
  loop_ok (ys : List Nat) (acc : Nat) :
      sumList.loop ys acc = ys.sum + acc := by
    cases ys with
    | nil => simp [sumList.loop]
    | cons y ys =>
      simp only [sumList.loop, List.sum_cons]
      rw [loop_ok ys (acc + y)]
      omega

end Exercise09


-- 10: 半分にし続ける関数の停止性 (8.5)

namespace Exercise10

def halveSteps (n : Nat) : Nat :=
  if h : n = 0 then 0
  else 1 + halveSteps (n / 2)
termination_by n
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

#eval halveSteps 8  -- 4
#eval halveSteps 15 -- 4
#check halveSteps.induct
#print axioms halveSteps

end Exercise10


-- 11: 辞書式順序：フェーズと残作業 (8.5)

namespace Exercise11

def phaseSteps : Nat → Nat → Nat
  | 0, 0 => 0
  | p + 1, 0 => 1 + phaseSteps p 3
  | p, w + 1 => 1 + phaseSteps p w
termination_by p w => (p, w)
decreasing_by
  all_goals simp_wf
  · apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    omega

#eval phaseSteps 2 1 -- 9
#eval phaseSteps 0 3 -- 3
#print axioms phaseSteps

end Exercise11


-- 12: 整礎帰納法：半減回数の上界 (8.5)

namespace Exercise12

def halveSteps (n : Nat) : Nat :=
  if h : n = 0 then 0
  else 1 + halveSteps (n / 2)
termination_by n
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem halve_le_wf (n : Nat) : halveSteps n ≤ n := by
  induction n using Nat.lt_wfRel.wf.induction
  rename_i n ih
  by_cases hz : n = 0
  · subst n
    simp [halveSteps]
  · have hd : n / 2 < n :=
      Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    have smaller := ih (n / 2) hd
    rw [halveSteps]
    simp only [dite_eq_right hz]
    omega

end Exercise12


-- 13: 関数帰納法：再帰回数の上界 (8.6)

namespace Exercise13

def halveSteps (n : Nat) : Nat :=
  if h : n = 0 then 0
  else 1 + halveSteps (n / 2)
termination_by n
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem halve_le (n : Nat) : halveSteps n ≤ n := by
  fun_induction halveSteps <;> omega

end Exercise13


-- 14: 関数帰納法：フェーズ処理の仕様 (8.6)

namespace Exercise14

def phaseSteps : Nat → Nat → Nat
  | 0, 0 => 0
  | p + 1, 0 => 1 + phaseSteps p 3
  | p, w + 1 => 1 + phaseSteps p w
termination_by p w => (p, w)
decreasing_by
  all_goals simp_wf
  · apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    omega

theorem phase_correct (p w : Nat) :
    phaseSteps p w = 4 * p + w := by
  fun_induction phaseSteps <;> omega

end Exercise14


-- 15: fun_cases：優先度付きディスパッチ (8.6)

namespace Exercise15

def choose : Bool → Bool → Nat
  | true, _ => 1
  | false, true => 2
  | false, false => 0

theorem low_selected (high low : Bool) (h : choose high low = 2) :
    high = false ∧ low = true := by
  revert h
  fun_cases choose high low <;> simp_all

end Exercise15


-- 16: 探索木の rank による停止性 (8.5–8.6)

namespace Exercise16

def walk (n : Nat) : List Nat :=
  if h : n = 0 then [0]
  else n :: walk (n / 2)
termination_by n
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem walk_bound (n : Nat) : (walk n).length ≤ n + 1 := by
  fun_induction walk <;> simp only [List.length_cons, List.length_nil] <;> omega

#eval walk 9 -- [9, 4, 2, 1, 0]

end Exercise16


-- 17: 相互再帰：偶奇判定 (8.7–8.10)

namespace Exercise17

mutual
  def evenB : Nat → Bool
    | 0 => true
    | n + 1 => oddB n
  def oddB : Nat → Bool
    | 0 => false
    | n + 1 => evenB n
end

theorem opposite (n : Nat) : evenB n = !(oddB n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evenB, oddB]
    rw [ih]
    cases oddB n <;> rfl

end Exercise17


-- 18: LTSを構造体で表現する (9.1–9.2)

namespace Exercise18

structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop

def counter : LTS Nat Unit where
  init := fun s => s = 0
  step := fun s _ t => t = s + 1

example : counter.init 0 := by
  rfl

example (s t : Nat) (h : counter.step s () t) : t = s + 1 := by
  exact h

end Exercise18


-- 19: レコード更新とフレーム条件 (9.2)

namespace Exercise19

structure Task where
  tid : Nat
  core : Nat
  ready : Bool
  deriving Repr

def migrate (s : Task) (c : Nat) : Task :=
  { s with core := c }

example (s : Task) (c : Nat) :
    (migrate s c).core = c ∧ (migrate s c).tid = s.tid ∧
    (migrate s c).ready = s.ready := by
  exact ⟨rfl, rfl, rfl⟩

example (s : Task) (a b : Nat) :
    migrate (migrate s a) b = migrate s b := by
  rfl

end Exercise19


-- 20: 不変条件付きLTS (9.3)

namespace Exercise20

structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop

structure SafeLTS (S E : Type) extends LTS S E where
  Inv : S → Prop
  init_safe : ∀ s, init s → Inv s
  step_safe : ∀ s e t, Inv s → step s e t → Inv t

def safeCounter : SafeLTS Nat Unit where
  init := fun s => s = 0
  step := fun s _ t => t = s + 1
  Inv := fun s => 0 ≤ s
  init_safe := fun s _ => Nat.zero_le s
  step_safe := fun _ _ t _ _ => Nat.zero_le t

#check safeCounter.toLTS
#check safeCounter.step_safe

end Exercise20


-- 21: 具体LTSから抽象LTSへの simulation (9.1–9.3, 7.7)

namespace Exercise21

structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop

structure Simulation {S T E : Type} (A : LTS S E) (B : LTS T E) where
  rel : S → T → Prop
  initial : ∀ s, A.init s → ∃ t, B.init t ∧ rel s t
  step : ∀ s e s' t, rel s t → A.step s e s' →
    ∃ t', B.step t e t' ∧ rel s' t' 

def concrete : LTS (Nat × Nat) Unit where
  init := fun s => s.1 = 0
  step := fun s _ s' => s'.1 = s.1 + 1

def abstractLTS : LTS Nat Unit where
  init := fun t => t = 0
  step := fun t _ t' => t' = t + 1

def counterSim : Simulation concrete abstractLTS where
  rel := fun s t => s.1 = t
  initial := by
    intro s hs
    exact ⟨s.1, hs, rfl⟩
  step := by
    intro s e s' t hrel hstep
    refine ⟨s'.1, ?_, rfl⟩
    change s'.1 = t + 1
    change s'.1 = s.1 + 1 at hstep
    rw [← hrel]
    exact hstep

end Exercise21


-- 22: 総合：simulation を実行列へ拡張 (9.1–9.3, 7.6–7.7)

namespace Exercise22

structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop

structure Simulation {S T E : Type} (A : LTS S E) (B : LTS T E) where
  rel : S → T → Prop
  initial : ∀ s, A.init s → ∃ t, B.init t ∧ rel s t
  step : ∀ s e s' t, rel s t → A.step s e s' →
    ∃ t', B.step t e t' ∧ rel s' t' 

inductive Run {S E : Type} (L : LTS S E) : S → List E → S → Prop where
  | nil (s : S) : Run L s [] s
  | cons {s m t : S} {e : E} {es : List E} :
      L.step s e m → Run L m es t → Run L s (e :: es) t

theorem simulate_run {S T E : Type}
    {A : LTS S E} {B : LTS T E} (sim : Simulation A B)
    {s s' : S} {t : T} {es : List E}
    (hr : Run A s es s') (hrel : sim.rel s t) :
    ∃ t', Run B t es t' ∧ sim.rel s' t' := by
  induction hr generalizing t with
  | nil s => exact ⟨t, Run.nil t, hrel⟩
  | @cons s m u e es hs hr ih =>
    obtain ⟨tm, hB, hrel'⟩ := sim.step s e m t hrel hs
    obtain ⟨tu, hrun, hlast⟩ := @ih tm hrel'
    exact ⟨tu, Run.cons hB hrun, hlast⟩

end Exercise22


-- 23: 型クラスを明示引数と比較する (10.1)

namespace Exercise23

class Ranked (α : Type) where
  rank : α → Nat

instance : Ranked Nat where
  rank := id

instance : Ranked (Nat × Nat) where
  rank := fun p => p.1 + p.2

def lessRank [Ranked α] (x y : α) : Prop :=
  Ranked.rank x < Ranked.rank y

#check @Ranked.rank
#synth Ranked Nat
#synth Ranked (Nat × Nat)
#eval Ranked.rank ((2, 3) : Nat × Nat) -- 5

end Exercise23


-- 24: インスタンスの連鎖 (10.1, 10.9)

namespace Exercise24

class Ranked (α : Type) where
  rank : α → Nat
instance : Ranked Nat where
  rank := id

instance [Ranked α] [Ranked β] : Ranked (α × β) where
  rank := fun p => Ranked.rank p.1 + Ranked.rank p.2

#synth Ranked (Nat × (Nat × Nat))
#eval Ranked.rank ((1, (2, 3)) : Nat × (Nat × Nat)) -- 6

end Exercise24


-- 25: 決定可能な命題と実行可能な判定 (10.8)

namespace Exercise25

def equalB {α : Type} [DecidableEq α] (s t : α) : Bool :=
  decide (s = t)

theorem equalB_spec {α : Type} [DecidableEq α] (s t : α) :
    equalB s t = true ↔ s = t := by
  simp [equalB]

#eval equalB (3 : Nat) 3 -- true
#eval equalB (3 : Nat) 5 -- false

end Exercise25


-- 26: 訪問済み集合の判定 (10.8–10.9)

namespace Exercise26

def freshB {S : Type} [DecidableEq S] (visited : List S) (s : S) : Bool :=
  decide (s ∉ visited)

theorem fresh_spec {S : Type} [DecidableEq S] (visited : List S) (s : S) :
    freshB visited s = true ↔ s ∉ visited := by
  simp [freshB]

#eval freshB [1, 2, 3] 4 -- true
#eval freshB [1, 2, 3] 2 -- false

end Exercise26


-- 27: 局所インスタンスと選択の範囲 (10.6–10.7, 10.9)

namespace Exercise27

class Ranked (α : Type) where
  rank : α → Nat
instance baseRank : Ranked Nat where
  rank := id

section
  local instance (priority := high) : Ranked Nat where
    rank := fun n => 2 * n
  example : Ranked.rank (3 : Nat) = 6 := by
    rfl
end

example : Ranked.rank (3 : Nat) = 3 := by
  rfl

end Exercise27


-- 28: 型クラスの読解：表示・型強制 (10.2–10.5, 10.10)

namespace Exercise28

structure TaskId where
  value : Nat

instance : Coe TaskId Nat where
  coe := TaskId.value

instance : ToString TaskId where
  toString := fun id => toString id.value

example (id : TaskId) : (id : Nat) = id.value := by
  rfl

#eval toString ({ value := 42 } : TaskId) -- "42"

end Exercise28
