import Lean

namespace RecursionLesson

theorem from_wellFounded {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) (P : α → Prop)
    (step : ∀ x, (∀ y, r y x → P y) → P x)
    (x : α) : P x := by
  exact wf.induction x step

def twice : Nat → Nat
  | 0 => 0
  | n + 1 => twice n + 2

#eval twice 3

example : twice 3 = 6 := by
  rfl

theorem twice_eq_add (n : Nat) : twice n = n + n := by
  induction n with
  | zero =>
      rfl
  | succ k ih =>
      simp only [twice]
      rw [ih]
      omega

def count : List Nat → Nat
  | [] => 0
  | _ :: xs => count xs + 1

theorem count_eq_length (xs : List Nat) : count xs = xs.length := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp only [count, List.length_cons]
      rw [ih]

def halveDepth (n : Nat) : Nat :=
  if n = 0 then 0 else halveDepth (n / 2) + 1
termination_by n
decreasing_by omega

#eval halveDepth 3

theorem halveDepth_le (n : Nat) : halveDepth n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hz : n = 0
      · simp [halveDepth, hz]
      · have hlt : n / 2 < n := by omega
        have small : halveDepth (n / 2) ≤ n / 2 := ih (n / 2) hlt
        rw [halveDepth]
        split <;> omega

def consume (todo done : List Nat) : Nat :=
  match todo with
  | [] => done.length
  | x :: xs => consume xs (x :: done)
termination_by todo.length
decreasing_by simp_all

theorem consume_total (todo done : List Nat) :
    consume todo done = todo.length + done.length := by
  induction todo generalizing done with
  | nil =>
      simp [consume]
  | cons x xs ih =>
      simp only [consume, List.length_cons]
      rw [ih]
      simp only [List.length_cons]
      omega

def countdown : Nat → Nat → Nat
  | 0, _ => 0
  | a + 1, 0 => countdown a 5 + 1
  | a + 1, b + 1 => countdown (a + 1) b + 1
termination_by a b => (a, b)
decreasing_by all_goals simp_wf <;> omega

#eval countdown 2 1

def twiceViaRec (n : Nat) : Nat :=
  Nat.rec 0 (fun _ previous => previous + 2) n

example : twiceViaRec 3 = 6 := by
  rfl

end RecursionLesson
