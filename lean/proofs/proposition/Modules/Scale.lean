import Extend
namespace LalondeSix
open Matrix
open scoped ComplexConjugate
noncomputable section

variable {M N R S : Type} [Fintype M] [Fintype N] [Fintype R] [Fintype S]
def sqF (X : Matrix M N ℂ) : ℂ := (X * Xᴴ).trace

theorem sqF_eq (X : Matrix M N ℂ) :
    sqF X = ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [sqF, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

theorem sqF_left [DecidableEq M] (P : Fin 6 → Matrix R M ℂ)
    (hp : gram P = 1) (X : Matrix M N ℂ) : (∑ a, sqF (P a * X)) = sqF X := by
  have h (a : Fin 6) : sqF (P a * X) = trace (((P a)ᴴ * P a) * (X * Xᴴ)) := by
    unfold sqF
    rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h, ← Matrix.trace_sum, ← Matrix.sum_mul]
  change trace (gram P * (X * Xᴴ)) = _
  rw [hp, Matrix.one_mul]
  rfl

theorem sqF_right [DecidableEq N] (Q : Fin 6 → Matrix S N ℂ)
    (hq : gram Q = 1) (X : Matrix M N ℂ) : (∑ b, sqF (X * (Q b)ᴴ)) = sqF X := by
  have h (b : Fin 6) : sqF (X * (Q b)ᴴ) = trace (X * ((Q b)ᴴ * Q b) * Xᴴ) := by
    simp only [sqF, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [h, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  change trace (X * gram Q * Xᴴ) = _
  rw [hq, Matrix.mul_one]
  rfl

def amp (a b : Fin 6) : ℂ := if a = b then (lalWeight a : ℂ) / 2 else 0

theorem sqF_smul (z : ℂ) (X : Matrix R S ℂ) : sqF (z • X) = z * star z * sqF X := by
  simp only [sqF, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, mul_assoc]
  ring

theorem sum_amp : (∑ a, ∑ b, amp a b * star (amp a b)) = 9/2 := by
  have diag (a : Fin 6) : (∑ b, amp a b * star (amp a b)) = amp a a * star (amp a a) := by
    rw [Finset.sum_eq_single a]
    · intro b _ hb
      simp [amp, Ne.symm hb]
    · simp
  simp only [diag]
  norm_num [Fin.sum_univ_succ, amp, lalWeight]

def normalizeAux (T : Matrix R S ℂ) : Matrix R S ℂ :=
  ((Real.sqrt 18 : ℂ) / 2) • T

theorem normalized [DecidableEq M] [DecidableEq N]
    (P : Fin 6 → Matrix R M ℂ) (Q : Fin 6 → Matrix S N ℂ)
    (X : Matrix M N ℂ) (T : Matrix R S ℂ)
    (hp : gram P = 1) (hq : gram Q = 1) (hu : sqF X = 1)
    (hb : ∀ a b, P a * X * (Q b)ᴴ = amp a b • T) :
    sqF (normalizeAux T) = 1 := by
  have h : (∑ a, ∑ b, sqF (P a * X * (Q b)ᴴ)) = 1 := by
    simp only [sqF_right Q hq, sqF_left P hp, hu]
  simp only [hb, sqF_smul, ← Finset.sum_mul, sum_amp] at h
  have eq : (Real.sqrt 18 : ℂ)^2 = 18 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 18)
  unfold normalizeAux
  rw [sqF_smul]
  have coeff : (Real.sqrt 18 : ℂ)/2 * star ((Real.sqrt 18 : ℂ)/2) = 9/2 := by
    simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
    linear_combination eq / 4
  rw [coeff]
  exact h

end
end LalondeSix
