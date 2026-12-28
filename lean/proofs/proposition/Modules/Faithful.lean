import RangeIso
namespace LalondeSix
open Matrix

variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Two occupied spaces, isometries back into both ambient spaces, the original
state as their image, and the two cancellation laws for the compressed state. -/
theorem faithful_core (X : Matrix M N ℂ) :
    ∃ (r s : ℕ) (L : Matrix M (Fin r) ℂ) (K : Matrix N (Fin s) ℂ)
      (Y : Matrix (Fin r) (Fin s) ℂ),
      Lᴴ * L = 1 ∧ Kᴴ * K = 1 ∧ X = L * Y * Kᴴ ∧
      (∀ E : Matrix (Fin r) (Fin r) ℂ, E * Y = 0 → E = 0) ∧
      (∀ F : Matrix (Fin s) (Fin s) ℂ, Y * F = 0 → F = 0) := by
  obtain ⟨r,L,hL,hX,hl⟩ := thin_left X
  obtain ⟨s,K,hK,hY,hr⟩ := thin_left Xᴴ
  have hk : X * (K * Kᴴ) = X := by
    have h := congrArg conjTranspose hY
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using h
  let Y := Lᴴ * X * K
  have left : L * Y = X * K := by
    unfold Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX]
  have right : Y * Kᴴ = Lᴴ * X := by
    unfold Y
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hk]
  refine ⟨r,s,L,K,Y,hL,hK,?_,?_,?_⟩
  · rw [left, Matrix.mul_assoc, hk]
  · intro E he
    apply hl
    rw [← right, ← Matrix.mul_assoc, he, Matrix.zero_mul]
  · intro F hf
    have h : X * K * F = 0 := by
      rw [← left, Matrix.mul_assoc, hf, Matrix.mul_zero]
    have hc := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at hc
    have hz := congrArg conjTranspose (hr _ hc)
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using hz

end LalondeSix
