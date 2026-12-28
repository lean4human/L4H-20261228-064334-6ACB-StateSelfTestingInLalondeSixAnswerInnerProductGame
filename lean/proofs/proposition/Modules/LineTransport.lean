import LineProjection
open Matrix
namespace LalondeSix
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

theorem RowAction.of_restriction
    {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ} (h : HighFrame P r s)
    {E F : Matrix A A ℂ} (same : (∑ i, P i) * E = F)
    {e : Matrix (Fin 4) (Fin 4) ℚ} (act : RowAction (highRow P r s) F e) :
    RowAction (highRow P r s) E e := by
  intro i
  rw [← act i, ← same, ← Matrix.mul_assoc, h.row_sum]

theorem RowAction.transfer (X : Matrix A B ℂ)
    (faith : ∀ R : Matrix B B ℂ, X * R = 0 → R = 0)
    {U : Fin 4 → Matrix A A ℂ} {V : Fin 4 → Matrix B B ℂ}
    (matched : ∀ i, U i * X = X * V i)
    {E : Matrix A A ℂ} {F : Matrix B B ℂ} (m : E * X = X * F)
    {e : Matrix (Fin 4) (Fin 4) ℚ} (a : RowAction U E e) : RowAction V F e := by
  intro i
  apply sub_eq_zero.mp
  apply faith
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← matched, Matrix.mul_assoc, ← m,
    ← Matrix.mul_assoc, a i, Matrix.sum_mul, Matrix.mul_sum]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, matched j, Matrix.mul_smul]

theorem HighFrame.line_and_low [DecidableEq A] {P : Fin 4 → Matrix A A ℂ}
    {r s : Matrix A A ℂ} (h : HighFrame P r s)
    (E F W : Matrix A A ℂ) (y branch : Fin 2)
    (he : RowAction (highRow P r s) E (highF y))
    (hf : RowAction (highRow P r s) F (highG y))
    (low : (1 - ∑ i, P i) * ((if y = 1 ∧ branch = 1 then E else 1 - E) *
      (if y = 0 ∧ branch = 0 then F else 1 - F)) = W) :
    (if y = 1 ∧ branch = 1 then E else 1 - E) *
      (if y = 0 ∧ branch = 0 then F else 1 - F) =
      (highCombo P r s (highLine y branch))ᴴ * highCombo P r s (highLine y branch) + W := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.line_factor E F y branch he hf] at low
  rw [← low]
  abel

end
end LalondeSix
