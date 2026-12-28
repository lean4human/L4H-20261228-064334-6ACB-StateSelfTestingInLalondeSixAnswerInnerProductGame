import Mathlib
open Matrix
namespace LalondeSix
noncomputable section

def flipFirst : Fin 4 → Fin 4 := ![1,0,3,2]
def flipSecond : Fin 4 → Fin 4 := ![2,3,0,1]

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The two flips act as commuting involutions on the four occupied summands.
No assumptions on the rank of these summands are made. -/
structure HighFrame (P : Fin 4 → Matrix A A ℂ) (r s : Matrix A A ℂ) : Prop where
  herm : ∀ i, (P i).IsHermitian
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  rHerm : r.IsHermitian
  sHerm : s.IsHermitian
  rSq : r * r = ∑ i, P i
  sSq : s * s = ∑ i, P i
  comm : r * s = s * r
  rShift : ∀ i, r * P i = P (flipFirst i) * r
  sShift : ∀ i, s * P i = P (flipSecond i) * s

def highRow (P : Fin 4 → Matrix A A ℂ) (r s : Matrix A A ℂ) :
    Fin 4 → Matrix A A ℂ := ![P 0, P 0 * r, P 0 * s, P 0 * r * s]

namespace HighFrame
variable {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ} (h : HighFrame P r s)
include h

theorem p_sum (i : Fin 4) : P i * (∑ j, P j) = P i := by
  rw [Matrix.mul_sum, Finset.sum_eq_single i, h.idem]
  · intro j _ hj
    exact h.orth _ _ (Ne.symm hj)
  · simp

theorem r_toggles (i : Fin 4) : r * P i * r = P (flipFirst i) := by
  rw [h.rShift, Matrix.mul_assoc, h.rSq, h.p_sum]

theorem s_toggles (i : Fin 4) : s * P i * s = P (flipSecond i) := by
  rw [h.sShift, Matrix.mul_assoc, h.sSq, h.p_sum]

theorem initial (i : Fin 4) : (highRow P r s i)ᴴ * highRow P r s i = P i := by
  have step (U t : Matrix A A ℂ) (ht : t.IsHermitian) :
      (U * t)ᴴ * (U * t) = t * (Uᴴ * U) * t := by
    simp only [conjTranspose_mul, ht.eq, Matrix.mul_assoc]
  have base : (P 0)ᴴ * P 0 = P 0 := by rw [(h.herm 0).eq, h.idem]
  fin_cases i
  · exact base
  · change (P 0 * r)ᴴ * (P 0 * r) = P 1
    rw [step _ _ h.rHerm, base, h.r_toggles]
    rfl
  · change (P 0 * s)ᴴ * (P 0 * s) = P 2
    rw [step _ _ h.sHerm, base, h.s_toggles]
    rfl
  · change (P 0 * r * s)ᴴ * (P 0 * r * s) = P 3
    rw [step _ _ h.sHerm, step _ _ h.rHerm, base, h.r_toggles, h.s_toggles]
    rfl

theorem onto (i : Fin 4) : highRow P r s i * (highRow P r s i)ᴴ = P 0 := by
  have step (U t : Matrix A A ℂ) (ht : t.IsHermitian) (ht' : t * t = ∑ i, P i)
      (hu : U * (∑ i, P i) = U) : (U * t) * (U * t)ᴴ = U * Uᴴ := by
    rw [conjTranspose_mul, ht.eq, ← Matrix.mul_assoc, Matrix.mul_assoc U t, ht', hu]
  have base : P 0 * (P 0)ᴴ = P 0 := by rw [(h.herm 0).eq, h.idem]
  have rr : P 0 * r * (P 0 * r)ᴴ = P 0 := (step _ _ h.rHerm h.rSq (h.p_sum 0)).trans base
  fin_cases i
  · exact base
  · exact rr
  · exact (step _ _ h.sHerm h.sSq (h.p_sum 0)).trans base
  · have b : P 0 * r * (∑ i, P i) = P 0 * r := by
      rw [← h.rSq, ← Matrix.mul_assoc, Matrix.mul_assoc (P 0) r r, h.rSq, h.p_sum]
    exact (step _ _ h.sHerm h.sSq b).trans rr

theorem row_left (i : Fin 4) : P 0 * highRow P r s i = highRow P r s i := by
  fin_cases i <;> simp [highRow, ← Matrix.mul_assoc, h.idem]

theorem row_right (i : Fin 4) : highRow P r s i * P i = highRow P r s i := by
  conv_lhs => rhs; rw [← h.initial i]
  rw [← Matrix.mul_assoc, h.onto, h.row_left]

theorem cross (i j : Fin 4) (hij : i ≠ j) :
    highRow P r s i * (highRow P r s j)ᴴ = 0 := by
  rw [← h.row_right i, ← h.row_right j, conjTranspose_mul, (h.herm j).eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (P i) (P j), h.orth i j hij,
    Matrix.mul_zero, Matrix.zero_mul]

end HighFrame
end
end LalondeSix
