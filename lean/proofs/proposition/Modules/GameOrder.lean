import Occupied
namespace LalondeSix
open Matrix Finset
noncomputable section

/-- The game's coordinates have four high blocks first. Extraction uses two low
blocks first. Output indices read the old labels 4,5,0,1,2,3. -/
def gameToOutput : Equiv.Perm (Fin 6) := Equiv.addRight 4

theorem gram_permute {A R : Type} [Fintype R] (P : Fin 6 → Matrix R A ℂ)
    (e : Equiv.Perm (Fin 6)) : gram (fun a => P (e a)) = gram P :=
  Equiv.sum_comp e (fun i => (P i)ᴴ * P i)

variable {A B R S : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] {m n : ℕ}

omit [Fintype R] [Fintype S] [DecidableEq A] [DecidableEq B] in
theorem blocks_permute
    (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (Y : Matrix A B ℂ) (T : Matrix R S ℂ)
    (off : ∀ i j, i ≠ j → P i * Y * (Q j)ᴴ = 0)
    (hi : ∀ i : Fin 6, i.val < 4 → P i * Y * (Q i)ᴴ = T)
    (lo : ∀ i : Fin 6, 4 ≤ i.val → P i * Y * (Q i)ᴴ = (1/2 : ℂ) • T)
    (a b : Fin 6) :
    P (gameToOutput a) * Y * (Q (gameToOutput b))ᴴ = amp a b • T := by
  by_cases hab : a = b
  · subst b
    by_cases ha : (gameToOutput a).val < 4
    · have w : lalWeight a = 2 := by
        revert ha; fin_cases a <;> decide
      rw [hi _ ha]
      norm_num [amp,w]
    · have w : lalWeight a = 1 := by
        revert ha; fin_cases a <;> decide
      rw [lo _ (Nat.le_of_not_gt ha)]
      simp [amp,w]
  · rw [off _ _ (gameToOutput.injective.ne hab)]
    simp [amp,hab]

theorem extract_game_order
    (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (L : Matrix (Fin m) A ℂ) (K : Matrix (Fin n) B ℂ) (Y : Matrix A B ℂ)
    (hL : Lᴴ * L = 1) (hK : Kᴴ * K = 1) (hx : X = L * Y * Kᴴ)
    (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (T : Matrix R S ℂ) (hp : gram P = 1) (hq : gram Q = 1)
    (off : ∀ i j, i ≠ j → P i * Y * (Q j)ᴴ = 0)
    (hi : ∀ i : Fin 6, i.val < 4 → P i * Y * (Q i)ᴴ = T)
    (lo : ∀ i : Fin 6, 4 ≤ i.val → P i * Y * (Q i)ᴴ = (1/2 : ℂ) • T) : lalExtract X := by
  exact extract_from_core hm hn X hu L K Y hL hK hx
    (fun a => P (gameToOutput a)) (fun b => Q (gameToOutput b)) T
    ((gram_permute P gameToOutput).trans hp) ((gram_permute Q gameToOutput).trans hq)
    (blocks_permute P Q Y T off hi lo)

omit [Fintype R] [Fintype S] [DecidableEq A] [DecidableEq B] in
theorem off_of_transport
    (Y : Matrix A B ℂ) (P : Fin 6 → Matrix R A ℂ) (Q : Fin 6 → Matrix S B ℂ)
    (U : Fin 6 → Matrix A A ℂ) (V : Fin 6 → Matrix B B ℂ)
    (matchY : ∀ i, U i * Y = Y * V i)
    (left : ∀ i, P i * U i = P i)
    (right : ∀ i j, i ≠ j → V i * (Q j)ᴴ = 0) (i j : Fin 6) (h : i ≠ j) :
    P i * Y * (Q j)ᴴ = 0 := by
  rw [← left i, Matrix.mul_assoc (P i) (U i), matchY, ← Matrix.mul_assoc (P i),
    Matrix.mul_assoc _ (V i), right i j h, Matrix.mul_zero]

end
end LalondeSix
