import HighLinear
open Matrix Finset
namespace LalondeSix
noncomputable section
variable {A : Type*} [Fintype A]

def RowAction (U : Fin 4 → Matrix A A ℂ) (E : Matrix A A ℂ)
    (e : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  ∀ i, U i * E = ∑ j, (e i j : ℂ) • U j

namespace RowAction
variable {U : Fin 4 → Matrix A A ℂ} {E F : Matrix A A ℂ}
  {e f : Matrix (Fin 4) (Fin 4) ℚ}

theorem mul (a : RowAction U E e) (b : RowAction U F f) :
    RowAction U (E * F) (e * f) := by
  intro i
  rw [← Matrix.mul_assoc, a]
  simp only [Matrix.sum_mul, Matrix.smul_mul, b _, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Rat.cast_sum, Rat.cast_mul, Finset.sum_smul]
  exact sum_comm

theorem add (a : RowAction U E e) (b : RowAction U F f) :
    RowAction U (E + F) (e + f) := by
  intro i
  simp only [Matrix.mul_add, a i, b i, Matrix.add_apply, Rat.cast_add, add_smul, sum_add_distrib]

theorem sub (a : RowAction U E e) (b : RowAction U F f) :
    RowAction U (E - F) (e - f) := by
  intro i
  simp only [Matrix.mul_sub, a i, b i, Matrix.sub_apply, Rat.cast_sub, sub_smul, sum_sub_distrib]

theorem scale (a : RowAction U E e) (q : ℚ) :
    RowAction U ((q : ℂ) • E) (q • e) := by
  intro i
  simp only [Matrix.mul_smul, a i, Finset.smul_sum, smul_smul, Matrix.smul_apply,
    smul_eq_mul, Rat.cast_mul]

theorem one [DecidableEq A] (U : Fin 4 → Matrix A A ℂ) : RowAction U 1 1 := by
  intro i
  simp [Matrix.one_apply, apply_ite Rat.cast, ite_smul]

end RowAction

namespace HighFrame
variable {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ} (h : HighFrame P r s)
include h

theorem row_sum (i : Fin 4) : highRow P r s i * (∑ j, P j) = highRow P r s i := by
  rw [Matrix.mul_sum]
  simp only [h.row_proj]
  simp

theorem acts_sum : RowAction (highRow P r s) (∑ j, P j) 1 := by
  intro i
  rw [h.row_sum]
  simp [Matrix.one_apply, apply_ite Rat.cast, ite_smul]

theorem reconstruct (E F : Matrix A A ℂ)
    (he : (∑ i, P i) * E = E) (hf : (∑ i, P i) * F = F)
    (rows : ∀ i, highRow P r s i * E = highRow P r s i * F) : E = F := by
  calc
    E = (∑ i, P i) * E := he.symm
    _ = (∑ i, P i) * F := by
      rw [← h.resolution, Matrix.sum_mul, Matrix.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Matrix.mul_assoc, rows, ← Matrix.mul_assoc]
    _ = F := hf

theorem line_projection {E : Matrix A A ℂ}
    (he : (∑ i, P i) * E = E) (w : Fin 4 → ℚ)
    (hact : RowAction (highRow P r s) E (Matrix.of fun i j => w i * w j)) :
    E = (highCombo P r s w)ᴴ * highCombo P r s w := by
  have c : highCombo P r s w * (∑ i, P i) = highCombo P r s w := by
    simp only [highCombo, Matrix.sum_mul, Matrix.smul_mul, h.row_sum]
  have d := congrArg conjTranspose c
  have hs : (∑ i, P i)ᴴ = ∑ i, P i := by
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ => (h.herm i).eq
  rw [conjTranspose_mul, hs] at d
  apply h.reconstruct _ _ he
  · rw [← Matrix.mul_assoc, d]
  · intro i
    rw [hact i, ← Matrix.mul_assoc, h.combo_entry, Matrix.smul_mul]
    simp only [highCombo, Matrix.mul_sum, Matrix.mul_smul, h.row_left, smul_sum,
      smul_smul, of_apply, Rat.cast_mul]

end HighFrame
end
end LalondeSix
