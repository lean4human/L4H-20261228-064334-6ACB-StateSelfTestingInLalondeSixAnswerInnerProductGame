import LineBridge
import CornerFaith
open Matrix
namespace LalondeSix
noncomputable section
variable {A B I J L M : Type*}
  [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  [DecidableEq I] [DecidableEq J]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem thin_product (X : Matrix A B ℂ) (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (Z : Matrix A A ℂ) (W : Matrix B B ℂ) (T : Matrix A B ℂ)
    (a : ℂ) (h : Z * X * Wᴴ = a • T) :
    Lᴴ * Z * X * (Kᴴ * W)ᴴ = a • (Lᴴ * T * K) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Lᴴ Z X,
    ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ, h, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq I] in
theorem HighFrame.thin_initial (h : HighFrame P r s)
    (L : Matrix A I ℂ) (hp : L * Lᴴ = P 0) (i : Fin 4) :
    (Lᴴ * highRow P r s i)ᴴ * (Lᴴ * highRow P r s i) = P i := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc L Lᴴ, hp, h.row_left, h.initial]

theorem HighFrame.thin_final (h : HighFrame P r s)
    (L : Matrix A I ℂ) (hl : Lᴴ * L = 1) (hp : L * Lᴴ = P 0) (i : Fin 4) :
    (Lᴴ * highRow P r s i) * (Lᴴ * highRow P r s i)ᴴ = 1 := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Lᴴ, h.onto, ← hp, ← Matrix.mul_assoc, hl, Matrix.one_mul, hl]

theorem HighFrame.thin_line (h : HighFrame Q u v)
    (K : Matrix B J ℂ) (hk : Kᴴ * K = 1) (hq : K * Kᴴ = Q 0) (y branch : Fin 2) :
    let W := Kᴴ * highCombo Q u v (highLine y branch)
    W * Wᴴ = 1 := by
  dsimp only
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Kᴴ, h.line_onto y branch, ← hq, ← Matrix.mul_assoc, hk, Matrix.one_mul, hk]

omit [Fintype J] [DecidableEq J] in
theorem thin_overlap (X : Matrix A B ℂ) (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = P 0)
    (hQ : HighFrame Q u v) (zero : P 0 * X = X * Q 0)
    (m₁ : r * X = X * u) (m₂ : s * X = X * v) (branch x y : Fin 2) :
    (Lᴴ * highRow P r s (aliceLine branch x)) * X *
       (Kᴴ * highCombo Q u v (highLine y branch))ᴴ =
      (if x = branch ∧ y = 1 then (1/2 : ℂ) else -1/2) • (Lᴴ * X * K) := by
  rw [thin_product X L K _ _ _ _ (branch_amplitude X hQ zero m₁ m₂ branch x y),
    ← Matrix.mul_assoc Lᴴ, ← hp, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
theorem thin_diagonal (X : Matrix A B ℂ) (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = P 0)
    (hQ : HighFrame Q u v) (zero : P 0 * X = X * Q 0)
    (m₁ : r * X = X * u) (m₂ : s * X = X * v) (i : Fin 4) :
    (Lᴴ * highRow P r s i) * X * (Kᴴ * highRow Q u v i)ᴴ = Lᴴ * X * K := by
  have h := high_block X hQ zero m₁ m₂ i i
  rw [ite_eq_left rfl] at h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Lᴴ _ X,
    ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ, h, ← Matrix.mul_assoc Lᴴ,
    ← hp, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]

end
end LalondeSix
