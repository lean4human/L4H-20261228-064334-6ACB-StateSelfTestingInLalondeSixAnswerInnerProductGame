import RangeIso
open Matrix
namespace LalondeSix
noncomputable section

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

/-- Parametrise the image of any projection by an orthonormal family. Zero rank is allowed. -/
theorem projection_basis (P : Matrix A A ℂ) (h : P.IsHermitian) (hp : P * P = P) :
    ∃ (k : ℕ) (L : Matrix A (Fin k) ℂ), Lᴴ * L = 1 ∧ L * Lᴴ = P := by
  obtain ⟨k,L,hl,hs,hf⟩ := thin_left P
  have z : Lᴴ * P * L = 1 := by
    apply sub_eq_zero.mp
    apply hf
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Lᴴ * P), ← Matrix.mul_assoc L Lᴴ,
      hs, Matrix.mul_assoc, hp, sub_self]
  have a : Lᴴ * P = Lᴴ := by
    have he := congrArg (fun M => M * Lᴴ) z
    change Lᴴ * P * L * Lᴴ = 1 * Lᴴ at he
    have h' := congrArg conjTranspose hs
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, h.eq] at h'
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h', Matrix.one_mul] at he
    exact he
  refine ⟨k,L,hl,?_⟩
  simpa only [Matrix.mul_assoc, a] using hs

omit [DecidableEq A] [DecidableEq B] in
theorem corner_faithful
    (X : Matrix A B ℂ) (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (hl : Lᴴ * L = 1) (hk : Kᴴ * K = 1) (matchP : L * Lᴴ * X = X * (K * Kᴴ))
    (left : ∀ E : Matrix A A ℂ, E * X = 0 → E = 0)
    (right : ∀ F : Matrix B B ℂ, X * F = 0 → F = 0) :
    (∀ E : Matrix I I ℂ, E * (Lᴴ * X * K) = 0 → E = 0) ∧
    (∀ F : Matrix J J ℂ, (Lᴴ * X * K) * F = 0 → F = 0) := by
  have l : Lᴴ * X * K * Kᴴ = Lᴴ * X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← matchP, ← Matrix.mul_assoc Lᴴ,
      ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]
  have k : L * (Lᴴ * X * K) = X * K := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matchP, Matrix.mul_assoc,
      Matrix.mul_assoc K, hk, Matrix.mul_one]
  constructor
  · intro E he
    have hz : L * E * Lᴴ = 0 := by
      apply left
      rw [Matrix.mul_assoc, ← l, Matrix.mul_assoc L E, ← Matrix.mul_assoc E,
        he, Matrix.zero_mul, Matrix.mul_zero]
    have h := congrArg (fun Z => Lᴴ * Z * L) hz
    rw [← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul, Matrix.mul_assoc,
      hl, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h
    exact h
  · intro F hf
    have hz : K * F * Kᴴ = 0 := by
      apply right
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc L _ F,
        hf, Matrix.mul_zero, Matrix.zero_mul]
    have h := congrArg (fun Z => Kᴴ * Z * K) hz
    rw [← Matrix.mul_assoc Kᴴ, ← Matrix.mul_assoc Kᴴ, hk, Matrix.one_mul, Matrix.mul_assoc,
      hk, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h
    exact h

end
end LalondeSix
