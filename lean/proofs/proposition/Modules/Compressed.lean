import Coordinates
import Faithful
import Occupied

open Matrix
open scoped ComplexOrder

namespace LalondeSix

theorem exists_strategy_core {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (hgame : lalPerfect X) :
    ∃ (r s : ℕ) (L : Matrix (Fin m) (Fin r) ℂ) (K : Matrix (Fin n) (Fin s) ℂ)
      (S : Strategy (A := Fin r) (B := Fin s)),
      Lᴴ * L = 1 ∧ Kᴴ * K = 1 ∧ X = L * S.state * Kᴴ := by
  obtain ⟨r, s, L, K, Y, hL, hK, hX, hl, hr⟩ := faithful_core X
  obtain ⟨E, F, hE, hF, hzero⟩ := perfect_products X hgame
  let S : Strategy (A := Fin r) (B := Fin s) :=
    { state := Y
      left := fun x a => Lᴴ * E x a * L
      right := fun y b => Kᴴ * F y b * K
      left_pos := fun x a => ((hE x).1 a).conjTranspose_mul_mul_same L
      right_pos := fun y b => ((hF y).1 b).conjTranspose_mul_mul_same K
      left_sum := fun x => by
        simp_rw [Matrix.mul_assoc Lᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul, (hE x).2,
          Matrix.one_mul, hL]
      right_sum := fun y => by
        simp_rw [Matrix.mul_assoc Kᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul, (hF y).2,
          Matrix.one_mul, hK]
      losing := fun x y a b hab => by
        calc
          (Lᴴ * E x a * L) * Y * (Kᴴ * F y b * K) =
              Lᴴ * (E x a * X * F y b) * K := by simp only [hX, Matrix.mul_assoc]
          _ = 0 := by simp [hzero x y a b hab]
      faithfulLeft := hl
      faithfulRight := hr }
  exact ⟨r, s, L, K, S, hL, hK, hX⟩


end LalondeSix
