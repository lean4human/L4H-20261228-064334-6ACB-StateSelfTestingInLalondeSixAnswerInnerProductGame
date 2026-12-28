import Extract
namespace LalondeSix
open Matrix
noncomputable section

variable {A B M N R S : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype N]
  [Fintype R] [Fintype S] {m n : ℕ}

omit [Fintype M] in
theorem composed_gram [DecidableEq A] (P : Fin 6 → Matrix R A ℂ) (L : Matrix A M ℂ)
    (hp : gram P = 1) : gram (fun a => P a * L) = Lᴴ * L := by
  have h (a : Fin 6) : (P a * L)ᴴ * (P a * L) = Lᴴ * ((P a)ᴴ * P a) * L := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  unfold gram
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum]
  change Lᴴ * gram P * L = _
  rw [hp, Matrix.mul_one]

omit [Fintype R] [Fintype S] in
theorem composed_block (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (L : Matrix A M ℂ) (K : Matrix B N ℂ) (X : Matrix M N ℂ) (a b : Fin 6) :
    (P a * L) * X * (Q b * K)ᴴ = P a * (L * X * Kᴴ) * (Q b)ᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem extract_on_support [DecidableEq A] [DecidableEq B]
    (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (L : Matrix A (Fin m) ℂ) (K : Matrix B (Fin n) ℂ)
    (hL : L * Lᴴ = 1) (hK : K * Kᴴ = 1)
    (hl : Lᴴ * L * X = X) (hr : X * (Kᴴ * K) = X)
    (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (T : Matrix R S ℂ) (hp : gram P = 1) (hq : gram Q = 1)
    (hb : ∀ a b, P a * (L * X * Kᴴ) * (Q b)ᴴ = amp a b • T) : lalExtract X := by
  refine extract_of_blocks hm hn X hu (fun a => P a * L) (fun b => Q b * K) T ?_ ?_ ?_ ?_ ?_
  · rw [composed_gram P L hp, Matrix.mul_assoc, ← Matrix.mul_assoc L Lᴴ, hL, Matrix.one_mul]
  · rw [composed_gram Q K hq, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hK, Matrix.one_mul]
  · rw [composed_gram P L hp, hl]
  · rw [composed_gram Q K hq, hr]
  · intro a b
    rw [composed_block P Q L K X, hb]

/-- Alternative input in terms of two embeddings of the occupied spaces into
the original ones, with the state given by its compressed form. -/
theorem extract_from_core [DecidableEq A] [DecidableEq B]
    (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (L : Matrix (Fin m) A ℂ) (K : Matrix (Fin n) B ℂ) (Y : Matrix A B ℂ)
    (hL : Lᴴ * L = 1) (hK : Kᴴ * K = 1) (hx : X = L * Y * Kᴴ)
    (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (T : Matrix R S ℂ) (hp : gram P = 1) (hq : gram Q = 1)
    (hb : ∀ a b, P a * Y * (Q b)ᴴ = amp a b • T) : lalExtract X := by
  have h1 : Lᴴ * (Lᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose, hL]
  have h2 : Kᴴ * (Kᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose, hK]
  refine extract_on_support hm hn X hu Lᴴ Kᴴ h1 h2 ?_ ?_ P Q T hp hq ?_
  · rw [conjTranspose_conjTranspose, hx, Matrix.mul_assoc L Lᴴ, ← Matrix.mul_assoc Lᴴ,
      ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul, Matrix.mul_assoc]
  · rw [conjTranspose_conjTranspose, hx, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hK, Matrix.one_mul]
  · have h : Lᴴ * X * (Kᴴ)ᴴ = Y := by
      rw [conjTranspose_conjTranspose, hx, ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ,
        hL, Matrix.one_mul, Matrix.mul_assoc, hK, Matrix.mul_one]
    rw [h]
    exact hb

end
end LalondeSix
