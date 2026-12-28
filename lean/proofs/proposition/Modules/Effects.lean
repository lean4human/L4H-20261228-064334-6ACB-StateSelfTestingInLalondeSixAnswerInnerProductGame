import Mathlib
import Target

open Matrix
open scoped ComplexOrder MatrixOrder

namespace LalondeSix

section Effects

variable {A B : Type*} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_probability (X : Matrix A B ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, star (X i j) * E i k * F j l * X k l) =
      (Xᴴ * E * X * Fᵀ).trace := by
  calc
    _ = ∑ j, ∑ i, ∑ k, ∑ l, star (X i j) * E i k * F j l * X k l := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, star (X i j) * E i k * F j l * X k l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ k, star (X i j) * E i k * F j l * X k l := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ k, ∑ i, star (X i j) * E i k * F j l * X k l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
        Matrix.conjTranspose_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem product_zero_of_trace_zero (X : Matrix A B ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hzero : (Xᴴ * E * X * F).trace = 0) :
    E * X * F = 0 := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  change E = Uᴴ * U at hU
  change F = Vᴴ * V at hV
  let W := U * X * Vᴴ
  have htrace : (Wᴴ * W).trace = (Xᴴ * E * X * F).trace := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU, hV]
    rw [Matrix.trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  have hw : W = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (htrace.trans hzero)
  calc
    E * X * F = Uᴴ * W * V := by simp only [hU, hV, W, Matrix.mul_assoc]
    _ = 0 := by simp [hw]

theorem perfect_products {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (h : lalPerfect X) :
    ∃ (E : Fin 4 → Fin 6 → Matrix (Fin m) (Fin m) ℂ)
      (F : Fin 3 → Fin 6 → Matrix (Fin n) (Fin n) ℂ),
      (∀ x, lalPOVM (E x)) ∧ (∀ y, lalPOVM (F y)) ∧
      ∀ x y a b, lalLoses x y a b → E x a * X * F y b = 0 := by
  obtain ⟨E, F, hE, hF, hzero⟩ := h
  refine ⟨E, fun y b => (F y b)ᵀ, hE, ?_, ?_⟩
  · intro y
    refine ⟨fun b => (hF y).1 b |>.transpose, ?_⟩
    rw [← Matrix.transpose_sum, (hF y).2, Matrix.transpose_one]
  · intro x y a b hl
    exact product_zero_of_trace_zero X _ _ ((hE x).1 a) ((hF y).1 b).transpose
      ((trace_probability X (E x a) (F y b)).symm.trans (hzero x y a b hl))

theorem coarse_projectivity (X : Matrix A B ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (faithfulLeft : ∀ L : Matrix A A ℂ, L * X = 0 → L = 0)
    (faithfulRight : ∀ L : Matrix B B ℂ, X * L = 0 → L = 0)
    (h₁ : E * X * (1 - F) = 0) (h₂ : (1 - E) * X * F = 0) :
    E * E = E ∧ F * F = F ∧ E * X = X * F := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h₁
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h₂
  have h : E * X = X * F := h₁.trans h₂.symm
  refine ⟨sub_eq_zero.mp (faithfulLeft _ ?_), sub_eq_zero.mp (faithfulRight _ ?_), h⟩
  · rw [Matrix.sub_mul]
    apply sub_eq_zero.mpr
    calc
      (E * E) * X = E * (E * X) := Matrix.mul_assoc _ _ _
      _ = E * (X * F) := congrArg (E * ·) h
      _ = (E * X) * F := (Matrix.mul_assoc _ _ _).symm
      _ = E * X := h₁.symm
  · rw [Matrix.mul_sub]
    apply sub_eq_zero.mpr
    calc
      X * (F * F) = (X * F) * F := (Matrix.mul_assoc _ _ _).symm
      _ = (E * X) * F := congrArg (· * F) h.symm
      _ = X * F := h₂.symm

end Effects


end LalondeSix
