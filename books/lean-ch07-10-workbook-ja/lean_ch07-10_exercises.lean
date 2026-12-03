import Lean

-- Theorem Proving in Lean 4 第7〜10章対応・独自演習

-- Lean 4.36.0 対応。各 namespace は独立。sorry / TODO を埋めて使用する。


-- 01: タスク状態の列挙型と場合分け (7.1–7.2)

namespace Exercise01

inductive Task where
  | ready
  | running (core : Nat)
  | waiting
  deriving DecidableEq, Repr

def isRunning : Task → Bool :=
  sorry

theorem running_inv (s : Task) (h : isRunning s = true) :
    ∃ c, s = Task.running c := by
  sorry

end Exercise01


-- 02: 遷移関係を帰納的に定義する (7.3, 7.7)

namespace Exercise02

inductive State where
  | R | X | W
inductive Event where
  | dispatch | sleep | wake

inductive Step : State → Event → State → Prop where
  | dispatch : Step .R .dispatch .X
  -- TODO: add sleep and wake constructors

theorem run_only {e : Event} {t : State}
    (h : Step .X e t) : t = .W := by
  sorry

end Exercise02


-- 03: 到達可能性の推移律 (7.3, 7.6–7.7)

namespace Exercise03

inductive Reach {S : Type} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Reach R s s
  | tail {a b c : S} : Reach R a b → R b c → Reach R a c

theorem reach_trans {S : Type} {R : S → S → Prop}
    {a b c : S} (hab : Reach R a b) (hbc : Reach R b c) :
    Reach R a c := by
  sorry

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
  sorry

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
  sorry

end Exercise05


-- 06: 長さ付きトレース (7.7–7.8)

namespace Exercise06

inductive Trace : Nat → Type where
  | nil : Trace 0
  | cons {n : Nat} : Nat → Trace n → Trace (n + 1)

def toList {n : Nat} (t : Trace n) : List Nat :=
  sorry

theorem length_ok {n : Nat} (t : Trace n) :
    (toList t).length = n := by
  sorry

end Exercise06


-- 07: リストの再帰と帰納法の仮定 (8.1–8.3)

namespace Exercise07

def countAcc : List Nat → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => countAcc xs (acc + 1)

theorem count_ok (xs : List Nat) (acc : Nat) :
    countAcc xs acc = xs.length + acc := by
  sorry

end Exercise07


-- 08: 局所再帰で総和を計算する (8.4)

namespace Exercise08

def sumList (xs : List Nat) : Nat :=
  let rec loop (xs : List Nat) (acc : Nat) : Nat :=
    sorry
  loop xs 0

def sumListWhere (xs : List Nat) : Nat :=
  sorry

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
  sorry
where
  loop_ok (ys : List Nat) (acc : Nat) :
      sumList.loop ys acc = ys.sum + acc := by
    sorry

end Exercise09


-- 10: 半分にし続ける関数の停止性 (8.5)

namespace Exercise10

def halveSteps (n : Nat) : Nat :=
  if h : n = 0 then 0
  else 1 + halveSteps (n / 2)
termination_by n
decreasing_by
  sorry

end Exercise10


-- 11: 辞書式順序：フェーズと残作業 (8.5)

namespace Exercise11

def phaseSteps : Nat → Nat → Nat
  | 0, 0 => 0
  | p + 1, 0 => 1 + phaseSteps p 3
  | p, w + 1 => 1 + phaseSteps p w
termination_by p w => (p, w)
decreasing_by
  all_goals sorry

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
  sorry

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
  fun_induction halveSteps
  all_goals sorry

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
  sorry

end Exercise14


-- 15: fun_cases：優先度付きディスパッチ (8.6)

namespace Exercise15

def choose : Bool → Bool → Nat
  | true, _ => 1
  | false, true => 2
  | false, false => 0

theorem low_selected (high low : Bool) (h : choose high low = 2) :
    high = false ∧ low = true := by
  sorry

end Exercise15


-- 16: 探索木の rank による停止性 (8.5–8.6)

namespace Exercise16

def walk (n : Nat) : List Nat :=
  if h : n = 0 then [0]
  else n :: walk (n / 2)
termination_by n
decreasing_by
  sorry

theorem walk_bound (n : Nat) : (walk n).length ≤ n + 1 := by
  sorry

end Exercise16


-- 17: 相互再帰：偶奇判定 (8.7–8.10)

namespace Exercise17

mutual
  def evenB : Nat → Bool
    | 0 => true
    | n + 1 => sorry
  def oddB : Nat → Bool
    | 0 => false
    | n + 1 => sorry
end

theorem opposite (n : Nat) : evenB n = !(oddB n) := by
  sorry

end Exercise17


-- 18: LTSを構造体で表現する (9.1–9.2)

namespace Exercise18

structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop

def counter : LTS Nat Unit :=
  sorry

example : counter.init 0 := by
  sorry

example (s t : Nat) (h : counter.step s () t) : t = s + 1 := by
  sorry

end Exercise18


-- 19: レコード更新とフレーム条件 (9.2)

namespace Exercise19

structure Task where
  tid : Nat
  core : Nat
  ready : Bool
  deriving Repr

def migrate (s : Task) (c : Nat) : Task :=
  sorry

example (s : Task) (c : Nat) :
    (migrate s c).core = c ∧ (migrate s c).tid = s.tid ∧
    (migrate s c).ready = s.ready := by
  sorry

example (s : Task) (a b : Nat) :
    migrate (migrate s a) b = migrate s b := by
  sorry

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

def safeCounter : SafeLTS Nat Unit :=
  sorry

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

def counterSim : Simulation concrete abstractLTS := by
  sorry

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
  sorry

end Exercise22


-- 23: 型クラスを明示引数と比較する (10.1)

namespace Exercise23

class Ranked (α : Type) where
  rank : α → Nat

instance : Ranked Nat where
  rank := sorry

instance : Ranked (Nat × Nat) where
  rank := sorry

def lessRank [Ranked α] (x y : α) : Prop :=
  sorry

end Exercise23


-- 24: インスタンスの連鎖 (10.1, 10.9)

namespace Exercise24

class Ranked (α : Type) where
  rank : α → Nat
instance : Ranked Nat where
  rank := id

instance [Ranked α] [Ranked β] : Ranked (α × β) where
  rank := sorry

end Exercise24


-- 25: 決定可能な命題と実行可能な判定 (10.8)

namespace Exercise25

def equalB {α : Type} [DecidableEq α] (s t : α) : Bool :=
  sorry

theorem equalB_spec {α : Type} [DecidableEq α] (s t : α) :
    equalB s t = true ↔ s = t := by
  sorry

end Exercise25


-- 26: 訪問済み集合の判定 (10.8–10.9)

namespace Exercise26

def freshB {S : Type} [DecidableEq S] (visited : List S) (s : S) : Bool :=
  sorry

theorem fresh_spec {S : Type} [DecidableEq S] (visited : List S) (s : S) :
    freshB visited s = true ↔ s ∉ visited := by
  sorry

end Exercise26


-- 27: 局所インスタンスと選択の範囲 (10.6–10.7, 10.9)

namespace Exercise27

class Ranked (α : Type) where
  rank : α → Nat
instance baseRank : Ranked Nat where
  rank := id

section
  -- TODO: local instance
  example : Ranked.rank (3 : Nat) = 6 := by
    sorry
end

example : Ranked.rank (3 : Nat) = 3 := by
  sorry

end Exercise27


-- 28: 型クラスの読解：表示・型強制 (10.2–10.5, 10.10)

namespace Exercise28

structure TaskId where
  value : Nat

instance : Coe TaskId Nat where
  coe := sorry

instance : ToString TaskId where
  toString := sorry

example (id : TaskId) : (id : Nat) = id.value := by
  sorry

end Exercise28
