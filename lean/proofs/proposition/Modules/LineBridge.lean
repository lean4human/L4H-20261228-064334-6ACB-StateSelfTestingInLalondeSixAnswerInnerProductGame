import HighLinear
import HighLines
open Matrix
namespace LalondeSix
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

theorem highLine_unit (y branch : Fin 2) :
    (∑ i, highLine y branch i * highLine y branch i) = 1 := by
  fin_cases y <;> fin_cases branch <;> norm_num [highLine, Fin.sum_univ_four]

theorem HighFrame.line_onto (h : HighFrame Q u v) (y branch : Fin 2) :
    let W := highCombo Q u v (highLine y branch)
    W * Wᴴ = Q 0 := by
  dsimp only
  rw [h.combo_pair, highLine_unit, Rat.cast_one, one_smul]

theorem branch_amplitude (X : Matrix A B ℂ) (hQ : HighFrame Q u v)
    (zero : P 0 * X = X * Q 0) (m₁ : r * X = X * u) (m₂ : s * X = X * v)
    (branch x y : Fin 2) :
    highRow P r s (aliceLine branch x) * X * (highCombo Q u v (highLine y branch))ᴴ =
      (if x = branch ∧ y = 1 then (1/2 : ℂ) else -1/2) • (P 0 * X) := by
  rw [high_overlap_entry X hQ zero m₁ m₂, high_overlap]
  split <;> norm_num

end
end LalondeSix
