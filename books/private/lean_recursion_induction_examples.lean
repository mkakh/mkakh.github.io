import Lean

namespace RecursionLesson

universe u v

def Ind {α : Sort u} (r : α → α → Prop) : Prop :=
  ∀ P : α → Prop,
    (∀ x, (∀ y, r y x → P y) → P x) → ∀ x, P x

theorem wf_iff_ind {α : Sort u} (r : α → α → Prop) :
    WellFounded r ↔ Ind r := by
  constructor
  · intro wf P step x
    exact wf.induction x step
  · intro ind
    exact ⟨ind (Acc r) (fun x ih => Acc.intro x ih)⟩

def NatOrdinary : Prop :=
  ∀ P : Nat → Prop,
    P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n

def NatStrong : Prop := Ind (fun m n : Nat => m < n)

theorem ordinary_to_strong (ord : NatOrdinary) : NatStrong := by
  intro P step
  have hQ : ∀ n, ∀ m, m < n → P m := by
    apply ord (fun n => ∀ m, m < n → P m)
    · intro m hm
      omega
    · intro n ih m hm
      by_cases h : m < n
      · exact ih m h
      · have heq : m = n := by omega
        subst m
        exact step n ih
  intro n
  exact hQ (n + 1) n (by omega)

theorem strong_to_ordinary (strong : NatStrong) : NatOrdinary := by
  intro P base next
  apply strong P
  intro n ih
  cases n with
  | zero => exact base
  | succ n => exact next n (ih n (by omega))

theorem ordinary_iff_strong : NatOrdinary ↔ NatStrong :=
  ⟨ordinary_to_strong, strong_to_ordinary⟩

theorem nat_strong : NatStrong :=
  (wf_iff_ind _).mp Nat.lt_wfRel.wf

theorem measure_ind {α : Sort u} (μ : α → Nat) :
    Ind (fun y x => μ y < μ x) :=
  (wf_iff_ind _).mp (measure μ).wf

theorem inverse_image_ind {α : Sort u} {β : Sort v}
    {r : β → β → Prop} (wf : WellFounded r) (f : α → β) :
    Ind (fun y x => r (f y) (f x)) :=
  (wf_iff_ind _).mp (InvImage.wf f wf)

def LexNat : (Nat × Nat) → (Nat × Nat) → Prop :=
  Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)

theorem lex_ind : Ind LexNat :=
  (wf_iff_ind _).mp (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

theorem lex_ind_from_ordinary (ord : NatOrdinary) : Ind LexNat := by
  intro P step
  have outer : ∀ a, ∀ b, P (a, b) := by
    apply ordinary_to_strong ord (fun a => ∀ b, P (a, b))
    intro a iha
    apply ordinary_to_strong ord (fun b => P (a, b))
    intro b ihb
    apply step (a, b)
    intro y hy
    rcases y with ⟨a', b'⟩
    cases hy with
    | left _ _ h => exact iha a' h b'
    | right _ h => exact ihb b' h
  intro x
  exact outer x.1 x.2

theorem no_nat_rank_lex :
    ¬ ∃ μ : Nat × Nat → Nat,
      ∀ x y, LexNat x y → μ x < μ y := by
  rintro ⟨μ, hμ⟩
  have lower : ∀ n, n ≤ μ (0, n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have h := hμ (0, n) (0, n + 1) (Prod.Lex.right 0 (by omega))
        omega
  have hlt := hμ (0, μ (1, 0)) (1, 0) (Prod.Lex.left _ _ (by omega))
  have hlo := lower (μ (1, 0))
  omega

inductive Tail {α : Type u} : List α → List α → Prop where
  | step (a : α) (xs : List α) : Tail xs (a :: xs)

theorem tail_wf {α : Type u} : WellFounded (@Tail α) := by
  constructor
  intro xs
  induction xs with
  | nil =>
      apply Acc.intro
      intro ys h
      cases h
  | cons a xs ih =>
      apply Acc.intro
      intro ys h
      cases h
      exact ih

theorem tail_ind {α : Type u} : Ind (@Tail α) :=
  (wf_iff_ind _).mp tail_wf

theorem ind_subrelation {α : Sort u} {r s : α → α → Prop}
    (sub : ∀ {y x}, r y x → s y x) (hs : Ind s) : Ind r := by
  intro P step
  apply hs P
  intro x ih
  exact step x (fun y hy => ih y (sub hy))

end RecursionLesson
