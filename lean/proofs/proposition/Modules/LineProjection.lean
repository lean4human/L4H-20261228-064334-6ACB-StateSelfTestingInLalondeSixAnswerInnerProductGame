import RowAction
import HighLines
open Matrix
namespace LalondeSix
noncomputable section
variable {A : Type*} [Fintype A]

def firstSigns (P : Fin 4 → Matrix A A ℂ) := P 0 + P 1 - P 2 - P 3
def secondSigns (P : Fin 4 → Matrix A A ℂ) := P 0 - P 1 + P 2 - P 3

def firstTest (P : Fin 4 → Matrix A A ℂ) (r : Matrix A A ℂ) (y : Fin 2) :=
  if y = 0 then (1/2 : ℂ) • ((∑ i, P i) + firstSigns P * r)
  else (1/2 : ℂ) • ((∑ i, P i) - r)

def secondTest (P : Fin 4 → Matrix A A ℂ) (s : Matrix A A ℂ) (y : Fin 2) :=
  if y = 0 then (1/2 : ℂ) • ((∑ i, P i) + secondSigns P * s)
  else (1/2 : ℂ) • ((∑ i, P i) + s)

namespace HighFrame
variable {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ} (h : HighFrame P r s)
include h

theorem acts_r : RowAction (highRow P r s) r bitOne := by
  intro i
  rw [h.row_r]
  fin_cases i <;> simp [flipFirst, bitOne, Fin.sum_univ_four]

theorem acts_s : RowAction (highRow P r s) s bitTwo := by
  intro i
  rw [h.row_s]
  fin_cases i <;> simp [flipSecond, bitTwo, Fin.sum_univ_four]

theorem acts_sign1 : RowAction (highRow P r s) (firstSigns P) signOne := by
  intro i
  simp only [firstSigns, Matrix.mul_sub, Matrix.mul_add, h.row_proj]
  fin_cases i <;> norm_num [signOne, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem acts_sign2 : RowAction (highRow P r s) (secondSigns P) signTwo := by
  intro i
  simp only [secondSigns, Matrix.mul_sub, Matrix.mul_add, h.row_proj]
  fin_cases i <;> norm_num [signTwo, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem acts_first (y : Fin 2) :
    RowAction (highRow P r s) (firstTest P r y) (highF y) := by
  fin_cases y
  · simpa [firstTest, highF] using (h.acts_sum.add (h.acts_sign1.mul h.acts_r)).scale (1/2)
  · simpa [firstTest, highF] using (h.acts_sum.sub h.acts_r).scale (1/2)

theorem acts_second (y : Fin 2) :
    RowAction (highRow P r s) (secondTest P s y) (highG y) := by
  fin_cases y
  · simpa [secondTest, highG] using (h.acts_sum.add (h.acts_sign2.mul h.acts_s)).scale (1/2)
  · simpa [secondTest, highG] using (h.acts_sum.add h.acts_s).scale (1/2)

theorem line_factor [DecidableEq A] (E F : Matrix A A ℂ) (y branch : Fin 2)
    (he : RowAction (highRow P r s) E (highF y))
    (hf : RowAction (highRow P r s) F (highG y)) :
    let U := highCombo P r s (highLine y branch)
    let D := if y = 1 ∧ branch = 1 then E else 1 - E
    let G := if y = 0 ∧ branch = 0 then F else 1 - F
    (∑ i, P i) * (D * G) = Uᴴ * U := by
  intro U D G
  have ha : RowAction (highRow P r s) D
      (if y = 1 ∧ branch = 1 then highF y else 1 - highF y) := by
    unfold D
    split
    · exact he
    · exact (RowAction.one _).sub he
  have hb : RowAction (highRow P r s) G
      (if y = 0 ∧ branch = 0 then highG y else 1 - highG y) := by
    unfold G
    split
    · exact hf
    · exact (RowAction.one _).sub hf
  have ht : (∑ i, P i) * (∑ i, P i) = ∑ i, P i := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => h.p_sum i)
  apply h.line_projection
  · rw [← Matrix.mul_assoc, ht]
  · have ht' := h.acts_sum.mul (ha.mul hb)
    rw [Matrix.one_mul] at ht'
    have hh : (if y = 1 ∧ branch = 1 then highF y else 1 - highF y) *
        (if y = 0 ∧ branch = 0 then highG y else 1 - highG y) =
          Matrix.of (fun i j => highLine y branch i * highLine y branch j) := by
      ext i j
      exact high_pair_projector y branch i j
    rw [hh] at ht'
    exact ht'

end HighFrame
end
end LalondeSix
