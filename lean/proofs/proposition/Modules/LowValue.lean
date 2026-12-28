import Reflections

open Matrix

namespace LalondeSix

variable {A B L M : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype M]

noncomputable def minusState (T : Matrix A B ℂ) (W : Matrix L M ℂ) : Matrix (A ⊕ L) (B ⊕ M) ℂ :=
  Matrix.fromBlocks ((-1/2 : ℂ) • T) 0 0 W

theorem low_value (T : Matrix A B ℂ) (W : Matrix L M ℂ)
    (R : Matrix (A ⊕ L) (A ⊕ L) ℂ) (C : Matrix (B ⊕ M) (B ⊕ M) ℂ)
    [DecidableEq B]
    (hmatch : R * minusState T W = minusState T W * C)
    (hunit : C.submatrix Sum.inl Sum.inr * (C.submatrix Sum.inl Sum.inr)ᴴ = 1) :
    R.submatrix Sum.inl Sum.inr * W * (-C.submatrix Sum.inl Sum.inr)ᴴ =
      (1/2 : ℂ) • T := by
  let U := R.submatrix Sum.inl Sum.inr
  let V := C.submatrix Sum.inl Sum.inr
  have h : U * W = ((-1/2 : ℂ) • T) * V := by
    ext i j
    have he := Matrix.ext_iff.mpr hmatch (Sum.inl i) (Sum.inr j)
    simpa [minusState, U, V, Matrix.mul_apply, Fintype.sum_sum_type] using he
  change U * W * (-V)ᴴ = _
  rw [h, Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.mul_assoc, hunit, Matrix.mul_one]
  rw [← neg_smul, neg_div, neg_neg]

variable [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq M]

theorem identified_low (T : Matrix A B ℂ) (W : Matrix L M ℂ)
    (R R' : Matrix (A ⊕ L) (A ⊕ L) ℂ) (C D : Matrix (B ⊕ M) (B ⊕ M) ℂ)
    (hR : R.IsHermitian) (hRR : R * R = 1) (hC : C.IsHermitian) (hCC : C * C = 1)
    (faithfulLeft : ∀ E : Matrix (A ⊕ L) (A ⊕ L) ℂ, E * minusState T W = 0 → E = 0)
    (faithfulRight : ∀ E : Matrix (B ⊕ M) (B ⊕ M) ℂ, minusState T W * E = 0 → E = 0)
    (h₀ : R * minusState T W = minusState T W * C)
    (h₁ : R' * minusState T W = minusState T W * C)
    (h₂ : R' * minusState T W = minusState T W * D)
    (hflip : R * (diagonal (signs : A ⊕ L → ℂ) * minusState T W) =
      -(diagonal (signs : A ⊕ L → ℂ) * minusState T W * D)) :
    ∃ U : Matrix A L ℂ, ∃ V : Matrix B M ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      U * W * (-V)ᴴ = (1/2 : ℂ) • T := by
  have hJ : diagonal (signs : A ⊕ L → ℂ) * minusState T W =
      minusState T W * diagonal (signs : B ⊕ M → ℂ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases i with i | i <;> rcases j with j | j <;> simp [signs, minusState]
  obtain ⟨_, _, hleft, hright⟩ := binary_exchanges _ _ R R' _ C D
    faithfulLeft faithfulRight hJ h₀ h₁ h₂ hflip
  obtain ⟨hu, hu'⟩ := off_diagonal_unitary R hR hRR hleft
  obtain ⟨hv, hv'⟩ := off_diagonal_unitary C hC hCC hright
  exact ⟨_, _, hu, hu', hv, hv', low_value T W R C h₀ hv⟩


end LalondeSix
