import HighMatch
open Matrix Finset
namespace LalondeSix
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

/-- Coordinates on a real line of the high subspace, with rational coefficients. -/
def highCombo (P : Fin 4 → Matrix A A ℂ) (r s : Matrix A A ℂ) (w : Fin 4 → ℚ) :=
  ∑ i, (w i : ℂ) • highRow P r s i

theorem highCombo_adj (P : Fin 4 → Matrix A A ℂ) (r s : Matrix A A ℂ)
    (w : Fin 4 → ℚ) : (highCombo P r s w)ᴴ = ∑ i, (w i : ℂ) • (highRow P r s i)ᴴ := by
  simp [highCombo, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

theorem HighFrame.combo_entry (h : HighFrame P r s) (w : Fin 4 → ℚ) (i : Fin 4) :
    highRow P r s i * (highCombo P r s w)ᴴ = (w i : ℂ) • P 0 := by
  rw [highCombo_adj, Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, h.onto]
  · intro j _ hn
    rw [Matrix.mul_smul, h.cross i j (Ne.symm hn), smul_zero]
  · simp

theorem HighFrame.combo_pair (h : HighFrame P r s) (w z : Fin 4 → ℚ) :
    highCombo P r s w * (highCombo P r s z)ᴴ =
      ((∑ i, w i * z i : ℚ) : ℂ) • P 0 := by
  unfold highCombo
  rw [Matrix.sum_mul]
  change (∑ i, ((w i : ℂ) • highRow P r s i) * (highCombo P r s z)ᴴ) = _
  simp only [Matrix.smul_mul, h.combo_entry, smul_smul, Rat.cast_sum, Rat.cast_mul,
    Finset.sum_smul]

theorem highCombo_match (X : Matrix A B ℂ) (zero : P 0 * X = X * Q 0)
    (m₁ : r * X = X * u) (m₂ : s * X = X * v) (w : Fin 4 → ℚ) :
    highCombo P r s w * X = X * highCombo Q u v w := by
  simp only [highCombo, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
    high_row_match X zero m₁ m₂]

theorem high_overlap_entry (X : Matrix A B ℂ) (hQ : HighFrame Q u v)
    (zero : P 0 * X = X * Q 0) (m₁ : r * X = X * u) (m₂ : s * X = X * v)
    (w : Fin 4 → ℚ) (i : Fin 4) :
    highRow P r s i * X * (highCombo Q u v w)ᴴ = (w i : ℂ) • (P 0 * X) := by
  rw [high_row_match X zero m₁ m₂, Matrix.mul_assoc, hQ.combo_entry, Matrix.mul_smul, zero]

theorem high_overlap_lines (X : Matrix A B ℂ) (hQ : HighFrame Q u v)
    (zero : P 0 * X = X * Q 0) (m₁ : r * X = X * u) (m₂ : s * X = X * v)
    (w z : Fin 4 → ℚ) :
    highCombo P r s w * X * (highCombo Q u v z)ᴴ =
      ((∑ i, w i * z i : ℚ) : ℂ) • (P 0 * X) := by
  rw [highCombo_match X zero m₁ m₂, Matrix.mul_assoc, hQ.combo_pair, Matrix.mul_smul, zero]

end
end LalondeSix
