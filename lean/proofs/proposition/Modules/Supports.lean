import Coordinates

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem Strategy.matching_add (S : Strategy (A := A) (B := B))
    {L₁ L₂ : Matrix A A ℂ} {R₁ R₂ : Matrix B B ℂ}
    (h₁ : S.matching L₁ R₁) (h₂ : S.matching L₂ R₂) : S.matching (L₁ + L₂) (R₁ + R₂) := by
  unfold Strategy.matching at *
  rw [Matrix.add_mul, Matrix.mul_add, h₁, h₂]

theorem Strategy.matching_compl (S : Strategy (A := A) (B := B))
    {L : Matrix A A ℂ} {R : Matrix B B ℂ} (h : S.matching L R) :
    S.matching (1 - L) (1 - R) := by
  unfold Strategy.matching at *
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]

theorem Strategy.base_row (S : Strategy (A := A) (B := B)) (i : Fin 18)
    (h : (agreements i).2.1 = 0) :
    S.leftCoarse (agreements i).1 (agreements i).2.2.1 =
      coarse S.projA (labels (agreements i).2.2.2) := by
  have h₁ := (S.table_match i).2.2
  rw [h] at h₁
  apply S.matching_unique h₁
  unfold Strategy.matching Strategy.rightCoarse coarse
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (S.coordinates i).1)

theorem Strategy.support_of_allowed (S : Strategy (A := A) (B := B))
    (x : Fin 4) (y : Fin 3) (a : Fin 6) (mask : ℕ)
    (P : Matrix A A ℂ) (hmatch : S.matching P (S.rightCoarse y mask))
    (h : ∀ b, selected mask b = false → lalLoses x y a b) : S.left x a * P = S.left x a := by
  have hz : S.left x a * S.state * (1 - S.rightCoarse y mask) = 0 := by
    rw [Strategy.rightCoarse, ← coarse_compl _ _ (S.right_sum y)]
    unfold coarse
    rw [Matrix.mul_sum]
    apply Finset.sum_eq_zero
    intro b hb
    apply S.losing
    apply h
    have hnot := Finset.mem_compl.mp hb
    cases hz : selected mask b with
    | false => rfl
    | true => exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
  have hcomp : (1 - P) * S.state = S.state * (1 - S.rightCoarse y mask) :=
    S.matching_compl hmatch
  have hx : S.left x a * (1 - P) = 0 := S.faithfulLeft _ (by
    rw [Matrix.mul_assoc, hcomp, ← Matrix.mul_assoc, hz])
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hx
  exact hx.symm

theorem Strategy.high_outcome (S : Strategy (A := A) (B := B)) (i : Fin 8)
    (P : Matrix A A ℂ)
    (h : S.matching P (S.rightCoarse (highRestrictions i).2.1 (highRestrictions i).2.2.2)) :
    S.left (highRestrictions i).1 (highRestrictions i).2.2.1 * P =
      S.left (highRestrictions i).1 (highRestrictions i).2.2.1 :=
  S.support_of_allowed _ _ _ _ P h (table_high i)

theorem Strategy.commute_from_right (S : Strategy (A := A) (B := B))
    {E G : Matrix A A ℂ} {F H : Matrix B B ℂ} (hE : S.matching E F) (hG : S.matching G H)
    (h : F * H = H * F) : E * G = G * E := by
  apply S.matching_unique (S.matching_mul hE hG)
  rw [h]
  exact S.matching_mul hG hE

theorem Strategy.same_question_commute (S : Strategy (A := A) (B := B))
    {E G : Matrix A A ℂ} (y : Fin 3) (r t : ℕ)
    (hE : S.matching E (S.rightCoarse y r)) (hG : S.matching G (S.rightCoarse y t))
    (hr : S.rightCoarse y r * S.rightCoarse y r = S.rightCoarse y r)
    (ht : S.rightCoarse y t * S.rightCoarse y t = S.rightCoarse y t) : E * G = G * E := by
  apply S.commute_from_right hE hG
  change coarse (S.right y) (labels r) * coarse (S.right y) (labels t) =
    coarse (S.right y) (labels t) * coarse (S.right y) (labels r)
  rw [coarse_intersection _ _ _ (S.right_pos y) (S.right_sum y) hr,
    coarse_intersection _ _ _ (S.right_pos y) (S.right_sum y) ht, Finset.inter_comm]


end LalondeSix
