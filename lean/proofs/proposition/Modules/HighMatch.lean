import HighFrame
open Matrix
namespace LalondeSix
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

namespace HighFrame
variable (h : HighFrame P r s)
include h

theorem row_r (i : Fin 4) : highRow P r s i * r = highRow P r s (flipFirst i) := by
  have base : P 0 * r * r = P 0 := by rw [Matrix.mul_assoc, h.rSq, h.p_sum]
  fin_cases i
  · rfl
  · exact base
  · change P 0 * s * r = P 0 * r * s
    rw [Matrix.mul_assoc, ← h.comm, ← Matrix.mul_assoc]
  · change P 0 * r * s * r = P 0 * s
    rw [Matrix.mul_assoc (P 0 * r), ← h.comm, ← Matrix.mul_assoc, base]

theorem row_s (i : Fin 4) : highRow P r s i * s = highRow P r s (flipSecond i) := by
  have base : P 0 * s * s = P 0 := by rw [Matrix.mul_assoc, h.sSq, h.p_sum]
  fin_cases i
  · rfl
  · rfl
  · exact base
  · change P 0 * r * s * s = P 0 * r
    rw [Matrix.mul_assoc (P 0) r s, h.comm, ← Matrix.mul_assoc, Matrix.mul_assoc (P 0 * s),
      h.comm, ← Matrix.mul_assoc, base]

theorem resolution : (∑ i, (highRow P r s i)ᴴ * highRow P r s i) = ∑ i, P i := by
  simp only [h.initial]

theorem row_proj (i j : Fin 4) :
    highRow P r s i * P j = if i = j then highRow P r s i else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, h.row_right]
  · rw [ite_eq_right hij, ← h.row_right i, Matrix.mul_assoc, h.orth i j hij, Matrix.mul_zero]

theorem row_pair (i j : Fin 4) :
    highRow P r s i * (highRow P r s j)ᴴ = if i = j then P 0 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, h.onto]
  · rw [ite_eq_right hij, h.cross i j hij]

end HighFrame

theorem high_row_match (X : Matrix A B ℂ) (zero : P 0 * X = X * Q 0)
    (m₁ : r * X = X * u) (m₂ : s * X = X * v) (i : Fin 4) :
    highRow P r s i * X = X * highRow Q u v i := by
  have step {L : Matrix A A ℂ} {R : Matrix B B ℂ} (h : L * X = X * R)
      {l : Matrix A A ℂ} {w : Matrix B B ℂ} (g : l * X = X * w) :
      L * l * X = X * (R * w) := by
    rw [Matrix.mul_assoc, g, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  fin_cases i
  · exact zero
  · exact step zero m₁
  · exact step zero m₂
  · exact step (step zero m₁) m₂

theorem high_block (X : Matrix A B ℂ) (hQ : HighFrame Q u v)
    (zero : P 0 * X = X * Q 0) (m₁ : r * X = X * u) (m₂ : s * X = X * v)
    (i j : Fin 4) :
    highRow P r s i * X * (highRow Q u v j)ᴴ = if i = j then P 0 * X else 0 := by
  rw [high_row_match X zero m₁ m₂, Matrix.mul_assoc, hQ.row_pair, zero]
  split <;> simp

/-- Matched partial isometries, with a common residual block P₀X. -/
theorem high_coordinates (X : Matrix A B ℂ) (hP : HighFrame P r s) (hQ : HighFrame Q u v)
    (matchP : ∀ i, P i * X = X * Q i) (m₁ : r * X = X * u) (m₂ : s * X = X * v) :
    ∃ (U : Fin 4 → Matrix A A ℂ) (V : Fin 4 → Matrix B B ℂ),
      (∀ i, (U i)ᴴ * U i = P i) ∧ (∀ i, U i * (U i)ᴴ = P 0) ∧
      (∀ i, (V i)ᴴ * V i = Q i) ∧ (∀ i, V i * (V i)ᴴ = Q 0) ∧
      (∀ i, U i * X = X * V i) ∧
      (∀ i, U i * X * (V i)ᴴ = P 0 * X) ∧
      (∀ i j, i ≠ j → U i * X * (V j)ᴴ = 0) := by
  have h := high_block X hQ (matchP 0) m₁ m₂
  exact ⟨highRow P r s, highRow Q u v, hP.initial, hP.onto, hQ.initial, hQ.onto,
    high_row_match X (matchP 0) m₁ m₂, fun i => (h i i).trans (ite_eq_left rfl),
    fun i j hij => (h i j).trans (ite_eq_right hij)⟩

end
end LalondeSix
