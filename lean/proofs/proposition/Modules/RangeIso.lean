import Mathlib
namespace LalondeSix
open Matrix Finset Unitary
open scoped ComplexOrder
noncomputable section
variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M]

/-- Choose exactly the nonzero eigenvector columns of a Hermitian matrix. -/
theorem thin_hermitian (H : Matrix M M ℂ) (h : H.IsHermitian) :
    ∃ (r : ℕ) (L : Matrix M (Fin r) ℂ) (v : Fin r → ℂ),
      Lᴴ * L = 1 ∧ (∀ i, v i ≠ 0) ∧ H = L * diagonal v * Lᴴ := by
  classical
  let U : Matrix M M ℂ := h.eigenvectorUnitary
  let d : M → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let I := {i // d i ≠ 0}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let L : Matrix M (Fin (Fintype.card I)) ℂ := U.submatrix id (fun j => (e j).val)
  have u : Uᴴ * U = 1 := coe_star_mul_self h.eigenvectorUnitary
  have hH : H = U * diagonal d * Uᴴ := by
    simpa only [conjStarAlgAut_apply, star_eq_conjTranspose] using h.spectral_theorem
  refine ⟨_, L, fun j => d (e j).val, ?_, fun j => (e j).property, ?_⟩
  · ext i j
    change (Uᴴ * U) (e i).val (e j).val = _
    rw [u, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.val_inj, Equiv.apply_eq_iff_eq]
  · rw [hH]
    ext i j
    simp only [mul_apply, conjTranspose_apply, diagonal_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true, L, submatrix_apply, id_eq]
    let f := fun k => U i k * d k * star (U j k)
    have hz : (∑ k : {i // ¬ d i ≠ 0}, f k.val) = 0 := by
      apply sum_eq_zero
      intro k _
      simp [f, not_ne_iff.mp k.property]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => d i ≠ 0) f, hz, add_zero]
    exact (e.sum_comp (fun k => f k.val)).symm

theorem thin_left (X : Matrix M N ℂ) :
    ∃ (r : ℕ) (L : Matrix M (Fin r) ℂ), Lᴴ * L = 1 ∧ L * Lᴴ * X = X ∧
      ∀ E : Matrix (Fin r) (Fin r) ℂ, E * (Lᴴ * X) = 0 → E = 0 := by
  obtain ⟨r,L,v,hl,hv,hx⟩ := thin_hermitian (X * Xᴴ) (isHermitian_mul_conjTranspose_self X)
  have hd : Lᴴ * (X * Xᴴ) * L = diagonal v := by
    rw [hx, ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul,
      Matrix.mul_assoc, hl, Matrix.mul_one]
  refine ⟨r,L,hl,?_,?_⟩
  · have z : (L * Lᴴ * X - X) * Xᴴ = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hx, Matrix.mul_assoc L Lᴴ,
        ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul, ← Matrix.mul_assoc, sub_self]
    apply sub_eq_zero.mp
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, z,
      Matrix.zero_mul, sub_self, Matrix.trace_zero]
  · intro E he
    have t : E * diagonal v = 0 := by
      rw [← hd, ← Matrix.mul_assoc Lᴴ X, ← Matrix.mul_assoc E, ← Matrix.mul_assoc E, he,
        Matrix.zero_mul, Matrix.zero_mul]
    ext i j
    have ht : E i j * v j = 0 := by
      simpa only [Matrix.mul_diagonal, Matrix.zero_apply] using
        congrArg (fun Z : Matrix (Fin r) (Fin r) ℂ => Z i j) t
    exact (mul_eq_zero.mp ht).resolve_right (hv j)

end
end LalondeSix
