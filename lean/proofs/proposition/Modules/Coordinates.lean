import Tables
import Coarse

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

structure Strategy where
  state : Matrix A B ℂ
  left : Fin 4 → Fin 6 → Matrix A A ℂ
  right : Fin 3 → Fin 6 → Matrix B B ℂ
  left_pos : ∀ x a, (left x a).PosSemidef
  right_pos : ∀ y b, (right y b).PosSemidef
  left_sum : ∀ x, (∑ a, left x a) = 1
  right_sum : ∀ y, (∑ b, right y b) = 1
  losing : ∀ x y a b, lalLoses x y a b → left x a * state * right y b = 0
  faithfulLeft : ∀ L : Matrix A A ℂ, L * state = 0 → L = 0
  faithfulRight : ∀ R : Matrix B B ℂ, state * R = 0 → R = 0

def labels (mask : ℕ) : Finset (Fin 6) := Finset.univ.filter (fun a => selected mask a = true)

def Strategy.leftCoarse (S : Strategy (A := A) (B := B)) (x : Fin 4) (mask : ℕ) :=
  coarse (S.left x) (labels mask)

def Strategy.rightCoarse (S : Strategy (A := A) (B := B)) (y : Fin 3) (mask : ℕ) :=
  coarse (S.right y) (labels mask)

def Strategy.matching (S : Strategy (A := A) (B := B)) (L : Matrix A A ℂ) (R : Matrix B B ℂ) : Prop :=
  L * S.state = S.state * R

theorem Strategy.table_match (S : Strategy (A := A) (B := B)) (i : Fin 18) :
    let L := S.leftCoarse (agreements i).1 (agreements i).2.2.1
    let R := S.rightCoarse (agreements i).2.1 (agreements i).2.2.2
    L * L = L ∧ R * R = R ∧ S.matching L R := by
  apply coarse_agreement S.state _ _ _ _ (S.left_sum _) (S.right_sum _)
    S.faithfulLeft S.faithfulRight
  intro a b hbad
  apply S.losing
  apply table_agreements i a b
  intro h
  exact hbad (by simp [labels, h])

theorem Strategy.matching_mul (S : Strategy (A := A) (B := B))
    {L₁ L₂ : Matrix A A ℂ} {R₁ R₂ : Matrix B B ℂ}
    (h₁ : S.matching L₁ R₁) (h₂ : S.matching L₂ R₂) :
    S.matching (L₁ * L₂) (R₁ * R₂) := by
  unfold Strategy.matching at *
  rw [Matrix.mul_assoc L₁ L₂, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]

theorem Strategy.matching_unique (S : Strategy (A := A) (B := B))
    {L₁ L₂ : Matrix A A ℂ} {R : Matrix B B ℂ}
    (h₁ : S.matching L₁ R) (h₂ : S.matching L₂ R) : L₁ = L₂ := by
  apply sub_eq_zero.mp
  apply S.faithfulLeft
  unfold Strategy.matching at *
  rw [Matrix.sub_mul, h₁, h₂, sub_self]

private def firstRow : Fin 6 → Fin 18 := ![0,0,1,1,2,3]

private def secondRow : Fin 6 → Fin 18 := ![6,7,6,7,4,5]

private theorem first_question (i : Fin 6) : (agreements (firstRow i)).2.1 = 0 := by
  fin_cases i <;> decide

private theorem second_question (i : Fin 6) : (agreements (secondRow i)).2.1 = 0 := by
  fin_cases i <;> decide

private theorem row_intersection (i : Fin 6) :
    labels (agreements (firstRow i)).2.2.2 ∩ labels (agreements (secondRow i)).2.2.2 = {i} := by
  fin_cases i <;> decide

def Strategy.projA (S : Strategy (A := A) (B := B)) (i : Fin 6) : Matrix A A ℂ :=
  S.leftCoarse (agreements (firstRow i)).1 (agreements (firstRow i)).2.2.1 *
    S.leftCoarse (agreements (secondRow i)).1 (agreements (secondRow i)).2.2.1

theorem Strategy.coordinates (S : Strategy (A := A) (B := B)) (i : Fin 6) :
    S.matching (S.projA i) (S.right 0 i) ∧ (S.projA i).IsHermitian ∧
      S.projA i * S.projA i = S.projA i ∧ S.right 0 i * S.right 0 i = S.right 0 i := by
  let l₁ := S.leftCoarse (agreements (firstRow i)).1 (agreements (firstRow i)).2.2.1
  let l₂ := S.leftCoarse (agreements (secondRow i)).1 (agreements (secondRow i)).2.2.1
  let t₁ := labels (agreements (firstRow i)).2.2.2
  let t₂ := labels (agreements (secondRow i)).2.2.2
  let r₁ := coarse (S.right 0) t₁
  let r₂ := coarse (S.right 0) t₂
  have h₁ : l₁*l₁=l₁ ∧ r₁*r₁=r₁ ∧ S.matching l₁ r₁ := by
    simpa only [l₁, r₁, t₁, Strategy.rightCoarse, first_question] using S.table_match (firstRow i)
  have h₂ : l₂*l₂=l₂ ∧ r₂*r₂=r₂ ∧ S.matching l₂ r₂ := by
    simpa only [l₂, r₂, t₂, Strategy.rightCoarse, second_question] using S.table_match (secondRow i)
  have hq : r₁ * r₂ = S.right 0 i := by
    change coarse (S.right 0) t₁ * coarse (S.right 0) t₂ = _
    rw [coarse_intersection _ _ _ (S.right_pos 0) (S.right_sum 0) h₁.2.1]
    change coarse _ (labels (agreements (firstRow i)).2.2.2 ∩
      labels (agreements (secondRow i)).2.2.2) = _
    rw [row_intersection]
    exact Finset.sum_singleton _ _
  have hr : r₂ * r₁ = r₁ * r₂ := by
    change coarse (S.right 0) t₂ * coarse (S.right 0) t₁ =
      coarse (S.right 0) t₁ * coarse (S.right 0) t₂
    rw [coarse_intersection _ _ _ (S.right_pos 0) (S.right_sum 0) h₂.2.1,
      coarse_intersection _ _ _ (S.right_pos 0) (S.right_sum 0) h₁.2.1, Finset.inter_comm]
  have hl : l₂ * l₁ = l₁ * l₂ := by
    apply S.matching_unique (S.matching_mul h₂.2.2 h₁.2.2)
    rw [hr]
    exact S.matching_mul h₁.2.2 h₂.2.2
  change S.matching (l₁ * l₂) (S.right 0 i) ∧ (l₁ * l₂).IsHermitian ∧
    (l₁ * l₂) * (l₁ * l₂) = l₁ * l₂ ∧ S.right 0 i * S.right 0 i = S.right 0 i
  refine ⟨hq ▸ S.matching_mul h₁.2.2 h₂.2.2, ?_, ?_, ?_⟩
  · have hl₁ : l₁.IsHermitian := coarse_hermitian _ _ (S.left_pos _)
    have hl₂ : l₂.IsHermitian := coarse_hermitian _ _ (S.left_pos _)
    change (l₁ * l₂)ᴴ = l₁ * l₂
    rw [conjTranspose_mul, hl₁.eq, hl₂.eq, hl]
  · calc
      (l₁ * l₂) * (l₁ * l₂) = l₁ * ((l₂ * l₁) * l₂) := by simp only [Matrix.mul_assoc]
      _ = (l₁ * l₁) * (l₂ * l₂) := by rw [hl]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁.1, h₂.1]
  · rw [← hq]
    calc
      (r₁ * r₂) * (r₁ * r₂) = r₁ * ((r₂ * r₁) * r₂) := by simp only [Matrix.mul_assoc]
      _ = (r₁ * r₁) * (r₂ * r₂) := by rw [hr]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁.2.1, h₂.2.1]

theorem Strategy.right_orthogonal (S : Strategy (A := A) (B := B))
    (i j : Fin 6) (h : i ≠ j) : S.right 0 i * S.right 0 j = 0 := by
  have hP : coarse (S.right 0) {i} * coarse (S.right 0) {i} = coarse (S.right 0) {i} := by
    simpa [coarse] using (S.coordinates i).2.2.2
  simpa [coarse, Ne.symm h] using
    (coarse_action (S.right 0) {i} (S.right_pos 0) (S.right_sum 0) hP j)

theorem Strategy.left_orthogonal (S : Strategy (A := A) (B := B))
    (i j : Fin 6) (h : i ≠ j) : S.projA i * S.projA j = 0 := by
  apply S.faithfulLeft
  have hmatch := S.matching_mul (S.coordinates i).1 (S.coordinates j).1
  unfold Strategy.matching at hmatch
  rw [hmatch, S.right_orthogonal i j h, Matrix.mul_zero]

theorem Strategy.projA_sum (S : Strategy (A := A) (B := B)) : (∑ i, S.projA i) = 1 := by
  apply sub_eq_zero.mp
  apply S.faithfulLeft
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
  have h (i) : S.projA i * S.state = S.state * S.right 0 i := (S.coordinates i).1
  simp_rw [h]
  rw [← Matrix.mul_sum, S.right_sum 0, Matrix.mul_one, sub_self]


end LalondeSix
