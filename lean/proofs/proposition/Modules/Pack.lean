import Scale

namespace LalondeSix
open Matrix
noncomputable section
variable {M N R S : Type} [Fintype M] [Fintype N] [Fintype R] [Fintype S]
variable {r s : ℕ}

def rows (e : Fin r ≃ R) (P : Fin 6 → Matrix R M ℂ) : Matrix (Fin 6 × Fin r) M ℂ :=
  Matrix.of fun x i => P x.1 (e x.2) i

def dualRows (e : Fin r ≃ R) (P : Fin 6 → Matrix R M ℂ) : Matrix (Fin 6 × Fin r) M ℂ :=
  Matrix.of fun x i => star (P x.1 (e x.2) i)

omit [Fintype M] in
theorem rows_gram (e : Fin r ≃ R) (P : Fin 6 → Matrix R M ℂ) :
    (rows e P)ᴴ * rows e P = gram P := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, rows,
    of_apply, gram, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact Equiv.sum_comp e (fun x => star (P a x i) * P a x j)

omit [Fintype M] in
theorem dualRows_iso [DecidableEq M] (e : Fin r ≃ R) (P : Fin 6 → Matrix R M ℂ)
    (hp : gram P = 1) : (dualRows e P)ᴴ * dualRows e P = 1 := by
  ext i j
  have h := congrArg (fun X : Matrix M M ℂ => X j i) ((rows_gram e P).trans hp)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dualRows, rows, of_apply, star_star,
    Matrix.one_apply] at h ⊢
  simpa only [mul_comm, eq_comm] using h

def asArray (e : Fin r ≃ R) (f : Fin s ≃ S) (T : Matrix R S ℂ) : Fin r → Fin s → ℂ :=
  fun i j => T (e i) (f j)

theorem asArray_unit (e : Fin r ≃ R) (f : Fin s ≃ S) (T : Matrix R S ℂ)
    (hu : sqF T = 1) : lalUnit (asArray e f T) := by
  rw [sqF_eq] at hu
  have h : (∑ i, ∑ j, Complex.normSq (T i j)) = 1 := by exact_mod_cast hu
  unfold lalUnit asArray
  rw [← h]
  exact Fintype.sum_equiv e _ _ (fun i =>
    Equiv.sum_comp f (fun j => Complex.normSq (T (e i) j)))

omit [Fintype R] [Fintype S] in
theorem block_entry (e : Fin r ≃ R) (f : Fin s ≃ S)
    (P : Fin 6 → Matrix R M ℂ) (Q : Fin 6 → Matrix S N ℂ) (X : Matrix M N ℂ)
    (a b : Fin 6) (i : Fin r) (j : Fin s) :
    (∑ k, ∑ l, rows e P (a,i) k * dualRows f Q (b,j) l * X k l) =
      (P a * X * (Q b)ᴴ) (e i) (f j) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rows, dualRows, of_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [Fintype R] [Fintype S] in
theorem amp_entry (T : Matrix R S ℂ) (a b : Fin 6) (i : R) (j : S) :
    (amp a b • T) i j =
      (if a = b then (lalWeight a : ℂ) / (Real.sqrt 18 : ℂ) else 0) * normalizeAux T i j := by
  have h : (Real.sqrt 18 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 18 ≠ 0 by positivity)
  simp only [amp, normalizeAux, Matrix.smul_apply, smul_eq_mul]
  split
  · field_simp
  · simp

end
end LalondeSix
