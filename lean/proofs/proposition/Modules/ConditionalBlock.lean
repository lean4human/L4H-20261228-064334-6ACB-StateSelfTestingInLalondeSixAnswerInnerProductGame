import ThinRows
import LowValue
open Matrix
namespace LalondeSix
noncomputable section
variable {A B I J M N : Type*}
  [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype M] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

omit [Fintype B] [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J]
  [DecidableEq N] in
theorem HighFrame.drop_low (h : HighFrame P r s) (F : Matrix A M ℂ) (hf : Fᴴ * F = 1)
    (orth : ∀ i, P i * (F * Fᴴ) = 0) (i : Fin 4) : highRow P r s i * F = 0 := by
  have ho : P i * F = 0 := by
    have he := congrArg (fun Z => Z * F) (orth i)
    change P i * (F * Fᴴ) * F = 0 * F at he
    rw [Matrix.mul_assoc, Matrix.mul_assoc F, hf, Matrix.mul_one, Matrix.zero_mul] at he
    exact he
  rw [← h.row_right i, Matrix.mul_assoc, ho, Matrix.mul_zero]

omit [Fintype A] [Fintype I] [Fintype J] [Fintype M] [DecidableEq I] [DecidableEq J]
  [DecidableEq M] in
theorem HighFrame.drop_low_combo (h : HighFrame Q u v) (F : Matrix B N ℂ)
    (hf : Fᴴ * F = 1) (orth : ∀ i, Q i * (F * Fᴴ) = 0) (w : Fin 4 → ℚ) :
    highCombo Q u v w * F = 0 := by
  simp only [highCombo, Matrix.sum_mul, Matrix.smul_mul, h.drop_low F hf orth, smul_zero,
    Finset.sum_const_zero]

omit [Fintype J] [DecidableEq J] in
theorem conditional_block (X : Matrix A B ℂ) (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (D : Matrix A M ℂ) (F : Matrix B N ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = P 0) (hd : Dᴴ * D = 1) (hf : Fᴴ * F = 1)
    (hP : HighFrame P r s) (hQ : HighFrame Q u v)
    (od : ∀ i, P i * (D * Dᴴ) = 0) (ofr : ∀ i, Q i * (F * Fᴴ) = 0)
    (low : D * Dᴴ * X = X * (F * Fᴴ))
    (zero : P 0 * X = X * Q 0)
    (m₁ : r * X = X * u) (m₂ : s * X = X * v) (branch x y : Fin 2) :
    let U := Lᴴ * highRow P r s (aliceLine branch x)
    let V := Kᴴ * highCombo Q u v (highLine y branch)
    fromRows U Dᴴ * X * (fromRows V Fᴴ)ᴴ =
      fromBlocks ((if x = branch ∧ y = 1 then (1/2 : ℂ) else -1/2) • (Lᴴ * X * K))
        0 0 (Dᴴ * X * F) := by
  intro U V
  have hU : U * D = 0 := by unfold U; rw [Matrix.mul_assoc, hP.drop_low D hd od, Matrix.mul_zero]
  have hV : V * F = 0 := by unfold V; rw [Matrix.mul_assoc, hQ.drop_low_combo F hf ofr, Matrix.mul_zero]
  have hf' : X * F = D * Dᴴ * X * F := by
    rw [low, Matrix.mul_assoc, Matrix.mul_assoc F, hf, Matrix.mul_one]
  have hd' : Dᴴ * X = Dᴴ * (X * (F * Fᴴ)) := by
    rw [← low, ← Matrix.mul_assoc Dᴴ, ← Matrix.mul_assoc Dᴴ, hd, Matrix.one_mul]
  have h₁ : U * X * F = 0 := by
    rw [Matrix.mul_assoc, hf', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hU, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have h₂ : Dᴴ * X * Vᴴ = 0 := by
    have hz := congrArg conjTranspose hV
    rw [conjTranspose_mul, conjTranspose_zero] at hz
    rw [hd', Matrix.mul_assoc, Matrix.mul_assoc X, Matrix.mul_assoc F, hz,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hz : U * X * Vᴴ =
      (if x = branch ∧ y = 1 then (1/2 : ℂ) else -1/2) • (Lᴴ * X * K) :=
    thin_overlap X L K hl hp hQ zero m₁ m₂ branch x y
  rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, conjTranspose_conjTranspose, hz, h₁, h₂]

end
end LalondeSix
