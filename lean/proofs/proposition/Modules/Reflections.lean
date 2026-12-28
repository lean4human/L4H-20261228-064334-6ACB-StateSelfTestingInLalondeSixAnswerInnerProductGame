import Mathlib

open Matrix

namespace LalondeSix

theorem high_exchanges {R : Type*} [Ring R] (r s z₁ z₂ : R)
    (hr : r * r = 1) (hs : s * s = 1) (hz₁ : z₁ * z₁ = 1) (hz₂ : z₂ * z₂ = 1)
    (hz : z₁ * z₂ = z₂ * z₁) (hcomm : r * s = s * r)
    (hprime : (z₁ * r) * (z₂ * s) = (z₂ * s) * (z₁ * r))
    (hflip : (z₁ * r) * (z₂ * s) = -(z₁ * z₂ * (r * s))) :
    r * z₂ = -(z₂ * r) ∧ s * z₁ = -(z₁ * s) := by
  constructor
  · calc
      r * z₂ = z₁ * ((z₁ * r) * (z₂ * s)) * s := by
        simp only [← mul_assoc]
        conv_rhs => rw [show z₁ * z₁ * r * z₂ * s * s =
          (z₁ * z₁) * (r * z₂) * (s * s) by noncomm_ring, hz₁, hs, one_mul, mul_one]
      _ = -(z₂ * r) := by
        rw [hflip]
        calc
          _ = -((z₁ * z₁) * (z₂ * r) * (s * s)) := by noncomm_ring
          _ = _ := by rw [hz₁, hs, one_mul, mul_one]
  · calc
      s * z₁ = z₂ * ((z₂ * s) * (z₁ * r)) * r := by
        rw [show z₂ * (z₂ * s * (z₁ * r)) * r =
          (z₂ * z₂) * (s * z₁) * (r * r) by noncomm_ring, hz₂, hr, one_mul, mul_one]
      _ = -(z₁ * s) := by
        rw [← hprime, hflip, hz, hcomm]
        calc
          _ = -((z₂ * z₂) * (z₁ * s) * (r * r)) := by noncomm_ring
          _ = _ := by rw [hz₂, hr, one_mul, mul_one]

variable {A B : Type*} [Fintype A] [Fintype B]

theorem binary_exchanges (X : Matrix A B ℂ)
    (J R R' : Matrix A A ℂ) (K C D : Matrix B B ℂ)
    (faithfulLeft : ∀ E : Matrix A A ℂ, E * X = 0 → E = 0)
    (faithfulRight : ∀ E : Matrix B B ℂ, X * E = 0 → E = 0)
    (hJ : J * X = X * K)
    (h₀ : R * X = X * C) (h₁ : R' * X = X * C) (h₂ : R' * X = X * D)
    (hflip : R * (J * X) = -(J * X * D)) :
    R' = R ∧ D = C ∧ R * J + J * R = 0 ∧ C * K + K * C = 0 := by
  have hR : R' = R := sub_eq_zero.mp (faithfulLeft (R' - R)
    (by rw [Matrix.sub_mul, h₁, h₀, sub_self]))
  have hD : D = C := sub_eq_zero.mp (faithfulRight (D - C)
    (by rw [Matrix.mul_sub, ← h₂, ← h₁, sub_self]))
  rw [hD] at hflip
  refine ⟨hR, hD, faithfulLeft _ ?_, faithfulRight _ ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc R J X, hflip, Matrix.mul_assoc J R X,
      h₀, ← Matrix.mul_assoc, neg_add_cancel]
  · have h₃ : X * C * K = -(X * K * C) := calc
      _ = R * (J * X) := by rw [← h₀, Matrix.mul_assoc, ← hJ]
      _ = _ := by rw [hflip, hJ]
    rw [Matrix.mul_add, ← Matrix.mul_assoc X C K, ← Matrix.mul_assoc X K C, h₃, neg_add_cancel]

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def signs : U ⊕ V → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)

theorem off_diagonal_unitary (R : Matrix (U ⊕ V) (U ⊕ V) ℂ)
    (hR : R.IsHermitian) (hunit : R * R = 1)
    (hflip : R * diagonal (signs : U ⊕ V → ℂ) + diagonal signs * R = 0) :
    let L := R.submatrix Sum.inl Sum.inr
    L * Lᴴ = 1 ∧ Lᴴ * L = 1 := by
  have hleft (i j : U) : R (Sum.inl i) (Sum.inl j) = 0 := by
    have h := Matrix.ext_iff.mpr hflip (Sum.inl i) (Sum.inl j)
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, signs,
      Sum.elim_inl] at h
    linear_combination -(1/2 : ℂ) * h
  have hright (i j : V) : R (Sum.inr i) (Sum.inr j) = 0 := by
    have h := Matrix.ext_iff.mpr hflip (Sum.inr i) (Sum.inr j)
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, signs,
      Sum.elim_inr] at h
    linear_combination (1/2 : ℂ) * h
  have hstar (i j : U ⊕ V) : star (R i j) = R j i := by
    exact congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) ℂ => M j i) hR.eq
  dsimp only
  constructor
  · ext i j
    have h := congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) ℂ => M (Sum.inl i) (Sum.inl j)) hunit
    simpa [mul_apply, Fintype.sum_sum_type, hleft, hstar, Matrix.one_apply] using h
  · ext i j
    have h := congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) ℂ => M (Sum.inr i) (Sum.inr j)) hunit
    simpa [mul_apply, Fintype.sum_sum_type, hright, hstar, Matrix.one_apply] using h


end LalondeSix
