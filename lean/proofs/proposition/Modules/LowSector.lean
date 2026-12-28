import LineTransport
open Matrix
namespace LalondeSix
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- On the two low coordinates, the two tests are respectively
(0, P₄) and (P₅, 0). This identity does not need the high action. -/
theorem low_masks (H P Q : Matrix A A ℂ) (E F : Fin 2 → Matrix A A ℂ)
    (hc : 1 - H = P + Q) (hE₀ : (1-H) * E 0 = 0) (hF₀ : (1-H) * F 0 = P)
    (hE₁ : (1-H) * E 1 = Q) (hF₁ : (1-H) * F 1 = 0)
    (p : P * (1-H) = P) (q : Q * (1-H) = Q)
    (y branch : Fin 2) :
    (1 - H) * ((if y = 1 ∧ branch = 1 then E y else 1 - E y) *
      (if y = 0 ∧ branch = 0 then F y else 1 - F y)) =
      if branch = 0 then P else Q := by
  have pf : P * F 1 = 0 := by rw [← p, Matrix.mul_assoc, hF₁, Matrix.mul_zero]
  have qf : Q * F 1 = 0 := by rw [← q, Matrix.mul_assoc, hF₁, Matrix.mul_zero]
  fin_cases y <;> fin_cases branch
  · change (1-H) * ((1-E 0) * F 0) = P
    rw [← Matrix.mul_assoc, Matrix.mul_sub (1-H), Matrix.mul_one, hE₀, sub_zero, hF₀]
  · change (1-H) * ((1-E 0) * (1-F 0)) = Q
    rw [← Matrix.mul_assoc, Matrix.mul_sub (1-H), Matrix.mul_one, hE₀, sub_zero, Matrix.mul_sub,
      Matrix.mul_one, hF₀, hc]
    abel
  · change (1-H) * ((1-E 1) * (1-F 1)) = P
    rw [← Matrix.mul_assoc, Matrix.mul_sub (1-H), Matrix.mul_one, hE₁, hc, add_sub_cancel_right,
      Matrix.mul_sub, Matrix.mul_one, pf, sub_zero]
  · change (1-H) * (E 1 * (1-F 1)) = Q
    rw [← Matrix.mul_assoc, hE₁, Matrix.mul_sub, Matrix.mul_one, qf, sub_zero]

namespace HighFrame
variable {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}

private theorem solve_plus (H E F : Matrix A A ℂ) (h : F = H * (2 * E - 1)) :
    H * E = (1/2 : ℂ) • (H + F) := by
  have eq : H + F = H * E + H * E := by rw [h]; noncomm_ring
  rw [eq, ← two_smul ℂ, smul_smul]
  norm_num

private theorem solve_minus (H E F : Matrix A A ℂ) (h : F = H * (1 - 2 * E)) :
    H * E = (1/2 : ℂ) • (H - F) := by
  have eq : H - F = H * E + H * E := by rw [h]; noncomm_ring
  rw [eq, ← two_smul ℂ, smul_smul]
  norm_num

theorem first_action (h : HighFrame P r s) (E : Fin 2 → Matrix A A ℂ)
    (a : firstSigns P * r = (∑ i, P i) * (2 * E 0 - 1))
    (b : r = (∑ i, P i) * (1 - 2 * E 1)) (y : Fin 2) :
    RowAction (highRow P r s) (E y) (highF y) := by
  refine RowAction.of_restriction h ?_ (h.acts_first y)
  fin_cases y
  · exact solve_plus _ _ _ a
  · exact solve_minus _ _ _ b

theorem second_action (h : HighFrame P r s) (F : Fin 2 → Matrix A A ℂ)
    (a : secondSigns P * s = (∑ i, P i) * (2 * F 0 - 1))
    (b : s = (∑ i, P i) * (2 * F 1 - 1)) (y : Fin 2) :
    RowAction (highRow P r s) (F y) (highG y) := by
  refine RowAction.of_restriction h ?_ (h.acts_second y)
  fin_cases y
  · exact solve_plus _ _ _ a
  · exact solve_plus _ _ _ b

end HighFrame
end
end LalondeSix
