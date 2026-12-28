import Mathlib
import Target
namespace LalondeSix
open Matrix
open scoped ComplexOrder
noncomputable section

variable {M N R S : Type} [Fintype M] [Fintype N] [Fintype R] [Fintype S]
  [DecidableEq M] [DecidableEq N]

def gram (P : Fin 6 → Matrix R M ℂ) : Matrix M M ℂ :=
  ∑ a, (P a)ᴴ * P a

omit [Fintype M] [DecidableEq M] in
theorem gram_adj (P : Fin 6 → Matrix R M ℂ) : (gram P)ᴴ = gram P := by
  simp [gram, Matrix.conjTranspose_sum]

def rest (P : Fin 6 → Matrix R M ℂ) (a : Fin 6) : Matrix M M ℂ :=
  if a = 0 then 1 - gram P else 0

def extendRows (P : Fin 6 → Matrix R M ℂ) (a : Fin 6) : Matrix (R ⊕ M) M ℂ :=
  fromRows (P a) (rest P a)

theorem extended_gram (P : Fin 6 → Matrix R M ℂ) (h : gram P * gram P = gram P) :
    gram (extendRows P) = 1 := by
  have haux : (∑ a, (rest P a)ᴴ * rest P a) = 1 - gram P := by
    rw [Finset.sum_eq_single 0]
    · simp only [rest, ite_true, conjTranspose_sub, conjTranspose_one, gram_adj,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h, sub_self, sub_zero]
    · intro a _ ha
      simp [rest, ha]
    · simp
  unfold gram
  simp only [extendRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, Finset.sum_add_distrib, haux]
  change gram P + (1 - gram P) = 1
  abel

def pad (T : Matrix R S ℂ) (M N : Type) : Matrix (R ⊕ M) (S ⊕ N) ℂ :=
  fromBlocks T 0 0 0

theorem extended_block
    (P : Fin 6 → Matrix R M ℂ) (Q : Fin 6 → Matrix S N ℂ) (X : Matrix M N ℂ)
    (hP : gram P * X = X) (hQ : X * gram Q = X) (a b : Fin 6) :
    extendRows P a * X * (extendRows Q b)ᴴ = pad (P a * X * (Q b)ᴴ) M N := by
  have h1 : rest P a * X = 0 := by
    unfold rest
    split <;> simp [Matrix.sub_mul, hP]
  have h2 : X * (rest Q b)ᴴ = 0 := by
    unfold rest
    split <;> simp [Matrix.mul_sub, gram_adj, hQ]
  unfold extendRows pad
  rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, h1, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_assoc (P a) X (rest Q b)ᴴ, h2, Matrix.mul_zero]

omit [Fintype R] [Fintype S] in
theorem pad_smul (z : ℂ) (T : Matrix R S ℂ) (M N : Type) :
    pad (z • T) M N = z • pad T M N := by
  ext i j
  cases i <;> cases j <;> simp [pad]

end
end LalondeSix
