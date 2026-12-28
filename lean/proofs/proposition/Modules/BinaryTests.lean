import Coordinates

open Matrix
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem Strategy.conditional_losing (S : Strategy (A := A) (B := B))
    (branch x y a b : Fin 2) (P : Matrix A A ℂ) (Q : Matrix B B ℂ)
    (hP : S.left (lateAlice x) (paired branch a) * P = S.left (lateAlice x) (paired branch a))
    (hQ : Q * S.right (lateBob y) (paired branch b) = S.right (lateBob y) (paired branch b))
    (h : if x = branch ∧ y = 1 then a = b else a ≠ b) :
    S.left (lateAlice x) (paired branch a) * (P * S.state * Q) *
      S.right (lateBob y) (paired branch b) = 0 := by
  calc
    _ = (S.left (lateAlice x) (paired branch a) * P) * S.state *
          (Q * S.right (lateBob y) (paired branch b)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by
      rw [hP, hQ]
      exact S.losing _ _ _ _ ((table_low branch x y a b).mpr h)

omit [DecidableEq A] [DecidableEq B] in
theorem binary_pair_agreement (X : Matrix A B ℂ) (P E₀ E₁ : Matrix A A ℂ)
    (Q F₀ F₁ : Matrix B B ℂ)
    (hP : P * X = X) (hQ : X * Q = X)
    (he : E₀ + E₁ = P) (hf : F₀ + F₁ = Q)
    (he₀ : E₀ * P = E₀) (hf₀ : Q * F₀ = F₀)
    (faithfulLeft : ∀ L : Matrix A A ℂ, L * P = L → L * X = 0 → L = 0)
    (faithfulRight : ∀ R : Matrix B B ℂ, Q * R = R → X * R = 0 → R = 0)
    (zero₀₁ : E₀ * X * F₁ = 0) (zero₁₀ : E₁ * X * F₀ = 0) :
    E₀ * E₀ = E₀ ∧ F₀ * F₀ = F₀ ∧ (E₁-E₀) * X = X * (F₁-F₀) := by
  have hleft : E₀ * X = E₀ * X * F₀ := calc
    _ = E₀ * X * Q := by rw [Matrix.mul_assoc, hQ]
    _ = _ := by rw [← hf, Matrix.mul_add, zero₀₁, add_zero]
  have hright : X * F₀ = E₀ * X * F₀ := calc
    _ = P * X * F₀ := by rw [hP]
    _ = _ := by rw [← he, Matrix.add_mul, Matrix.add_mul, zero₁₀, add_zero]
  have hmatch : E₀ * X = X * F₀ := hleft.trans hright.symm
  refine ⟨sub_eq_zero.mp (faithfulLeft _ ?_ ?_), sub_eq_zero.mp (faithfulRight _ ?_ ?_), ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_assoc E₀ E₀ P, he₀]
  · rw [Matrix.sub_mul]
    apply sub_eq_zero.mpr
    calc
      E₀ * E₀ * X = E₀ * (E₀ * X) := Matrix.mul_assoc _ _ _
      _ = E₀ * (X * F₀) := congrArg (E₀ * ·) hmatch
      _ = E₀ * X := by rw [← Matrix.mul_assoc, ← hleft]
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc Q F₀, hf₀]
  · rw [Matrix.mul_sub]
    apply sub_eq_zero.mpr
    calc
      X * (F₀ * F₀) = X * F₀ * F₀ := (Matrix.mul_assoc _ _ _).symm
      _ = E₀ * X * F₀ := by rw [hmatch]
      _ = X * F₀ := hright.symm
  · have he' : E₁ = P - E₀ := eq_sub_of_add_eq' he
    have hf' : F₁ = Q - F₀ := eq_sub_of_add_eq' hf
    rw [he', hf']
    simp only [Matrix.sub_mul, Matrix.mul_sub, hP, hQ, hmatch]

omit [DecidableEq A] in
theorem reflection_on_corner (P E₀ E₁ : Matrix A A ℂ)
    (hP : P * P = P) (he : E₀ + E₁ = P) (h₀ : E₀ * E₀ = E₀)
    (hL : P * E₀ = E₀) (hR : E₀ * P = E₀) :
    (E₁-E₀) * (E₁-E₀) = P := by
  have he' : E₁ = P - E₀ := eq_sub_of_add_eq' he
  rw [he']
  simp only [Matrix.mul_sub, Matrix.sub_mul, hP, h₀, hL, hR, sub_self, zero_sub]
  abel


end LalondeSix
