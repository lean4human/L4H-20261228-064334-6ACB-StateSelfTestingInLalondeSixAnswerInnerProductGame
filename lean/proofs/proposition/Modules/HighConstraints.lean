import Supports

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Strategy.f₁ (S : Strategy (A := A) (B := B)) := S.leftCoarse 0 6
def Strategy.g₁ (S : Strategy (A := A) (B := B)) := S.leftCoarse 1 25
def Strategy.f₂ (S : Strategy (A := A) (B := B)) := S.leftCoarse 0 37
def Strategy.g₂ (S : Strategy (A := A) (B := B)) := S.leftCoarse 1 40

def Strategy.c₁ (S : Strategy (A := A) (B := B)) :=
  S.f₁ * (1 - S.g₁) + (1 - S.f₁) * S.g₁

def Strategy.c₂ (S : Strategy (A := A) (B := B)) :=
  S.f₂ * S.g₂ + (1 - S.f₂) * (1 - S.g₂)

private theorem idem_compl {R : Type*} [Ring R] (P : R) (h : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]

theorem Strategy.commute₁ (S : Strategy (A := A) (B := B)) :
    S.f₁ * S.g₁ = S.g₁ * S.f₁ :=
  S.same_question_commute 1 3 13 (S.table_match 14).2.2 (S.table_match 15).2.2
    (S.table_match 14).2.1 (S.table_match 15).2.1

theorem Strategy.commute₂ (S : Strategy (A := A) (B := B)) :
    S.f₂ * S.g₂ = S.g₂ * S.f₂ :=
  S.same_question_commute 2 49 3 (S.table_match 16).2.2 (S.table_match 17).2.2
    (S.table_match 16).2.1 (S.table_match 17).2.1

private theorem right_c₁ (S : Strategy (A := A) (B := B)) :
    S.rightCoarse 1 3 * (1 - S.rightCoarse 1 13) +
      (1 - S.rightCoarse 1 3) * S.rightCoarse 1 13 = S.rightCoarse 1 14 := by
  have hp : coarse (S.right 1) (labels 3) * coarse (S.right 1) (labels 3) =
      coarse (S.right 1) (labels 3) := (S.table_match 14).2.1
  change coarse (S.right 1) (labels 3) * (1 - coarse (S.right 1) (labels 13)) +
      (1 - coarse (S.right 1) (labels 3)) * coarse (S.right 1) (labels 13) =
      coarse (S.right 1) (labels 14)
  have hpc : coarse (S.right 1) (labels 3)ᶜ * coarse (S.right 1) (labels 3)ᶜ =
      coarse (S.right 1) (labels 3)ᶜ := by
    rw [coarse_compl _ _ (S.right_sum 1)]
    exact idem_compl _ hp
  rw [← coarse_compl (S.right 1) (labels 3) (S.right_sum 1),
    ← coarse_compl (S.right 1) (labels 13) (S.right_sum 1)]
  rw [coarse_intersection _ _ _ (S.right_pos 1) (S.right_sum 1) hp,
    coarse_intersection _ _ _ (S.right_pos 1) (S.right_sum 1) hpc]
  have hd : Disjoint (labels 3 ∩ (labels 13)ᶜ) ((labels 3)ᶜ ∩ labels 13) := by decide
  have he : (labels 3 ∩ (labels 13)ᶜ) ∪ ((labels 3)ᶜ ∩ labels 13) = labels 14 := by decide
  unfold coarse
  rw [← Finset.sum_union hd, he]

private theorem right_c₂ (S : Strategy (A := A) (B := B)) :
    S.rightCoarse 2 49 * S.rightCoarse 2 3 +
      (1 - S.rightCoarse 2 49) * (1 - S.rightCoarse 2 3) = S.rightCoarse 2 13 := by
  have hp : coarse (S.right 2) (labels 49) * coarse (S.right 2) (labels 49) =
      coarse (S.right 2) (labels 49) := (S.table_match 16).2.1
  change coarse (S.right 2) (labels 49) * coarse (S.right 2) (labels 3) +
      (1 - coarse (S.right 2) (labels 49)) * (1 - coarse (S.right 2) (labels 3)) =
      coarse (S.right 2) (labels 13)
  have hpc : coarse (S.right 2) (labels 49)ᶜ * coarse (S.right 2) (labels 49)ᶜ =
      coarse (S.right 2) (labels 49)ᶜ := by
    rw [coarse_compl _ _ (S.right_sum 2)]
    exact idem_compl _ hp
  rw [← coarse_compl (S.right 2) (labels 49) (S.right_sum 2),
    ← coarse_compl (S.right 2) (labels 3) (S.right_sum 2)]
  rw [coarse_intersection _ _ _ (S.right_pos 2) (S.right_sum 2) hp,
    coarse_intersection _ _ _ (S.right_pos 2) (S.right_sum 2) hpc]
  have hd : Disjoint (labels 49 ∩ labels 3) ((labels 49)ᶜ ∩ (labels 3)ᶜ) := by decide
  have he : (labels 49 ∩ labels 3) ∪ ((labels 49)ᶜ ∩ (labels 3)ᶜ) = labels 13 := by decide
  unfold coarse
  rw [← Finset.sum_union hd, he]

theorem Strategy.agree_c₁ (S : Strategy (A := A) (B := B)) :
    S.matching S.c₁ (S.rightCoarse 1 14) := by
  rw [← right_c₁ S]
  exact S.matching_add (S.matching_mul (S.table_match 14).2.2
    (S.matching_compl (S.table_match 15).2.2))
    (S.matching_mul (S.matching_compl (S.table_match 14).2.2) (S.table_match 15).2.2)

theorem Strategy.agree_c₂ (S : Strategy (A := A) (B := B)) :
    S.matching S.c₂ (S.rightCoarse 2 13) := by
  rw [← right_c₂ S]
  exact S.matching_add (S.matching_mul (S.table_match 16).2.2 (S.table_match 17).2.2)
    (S.matching_mul (S.matching_compl (S.table_match 16).2.2)
      (S.matching_compl (S.table_match 17).2.2))

private theorem right_c₁_compl (S : Strategy (A := A) (B := B)) :
    1 - S.rightCoarse 1 14 = S.rightCoarse 1 49 := by
  change 1 - coarse (S.right 1) (labels 14) = coarse (S.right 1) (labels 49)
  rw [← coarse_compl _ _ (S.right_sum 1), show (labels 14)ᶜ = labels 49 by decide]

private theorem right_c₂_compl (S : Strategy (A := A) (B := B)) :
    1 - S.rightCoarse 2 13 = S.rightCoarse 2 50 := by
  change 1 - coarse (S.right 2) (labels 13) = coarse (S.right 2) (labels 50)
  rw [← coarse_compl _ _ (S.right_sum 2), show (labels 13)ᶜ = labels 50 by decide]

private theorem pair23 (S : Strategy (A := A) (B := B)) :
    S.left 2 0 + S.left 2 1 = S.projA 1 + S.projA 2 := by
  have h := S.base_row 8 (by decide)
  change coarse (S.left 2) (labels 3) = coarse S.projA (labels 6) at h
  simpa [coarse, show labels 3 = {0, 1} by decide, show labels 6 = {1, 2} by decide] using h

private theorem pair03 (S : Strategy (A := A) (B := B)) :
    S.left 3 0 + S.left 3 1 = S.projA 0 + S.projA 3 := by
  have h := S.base_row 11 (by decide)
  change coarse (S.left 3) (labels 3) = coarse S.projA (labels 9) at h
  simpa [coarse, show labels 3 = {0, 1} by decide, show labels 9 = {0, 3} by decide] using h

private theorem sum_times {R : Type*} [Ring R] (P Q C : R)
    (hp : P*C=P) (hq : Q*(1-C)=Q) : (P+Q)*C=P := by
  have hz : Q*C=0 := by
    rw [mul_sub, mul_one] at hq
    have he : Q + -(Q*C) = Q + 0 := by rw [← sub_eq_add_neg, hq, add_zero]
    exact neg_eq_zero.mp (add_left_cancel he)
  rw [add_mul, hp, hz, add_zero]

theorem Strategy.high_constraints (S : Strategy (A := A) (B := B)) :
    (S.projA 1 + S.projA 2) * S.c₁ = (S.projA 1 + S.projA 2) * S.c₂ ∧
    (S.projA 0 + S.projA 3) * (1 - S.c₁) = (S.projA 0 + S.projA 3) * S.c₂ := by
  have h₁ := S.agree_c₁
  have h₂ := S.agree_c₂
  have hc₁ := S.matching_compl h₁
  have hc₂ := S.matching_compl h₂
  rw [right_c₁_compl S] at hc₁
  rw [right_c₂_compl S] at hc₂
  rw [← pair23 S, ← pair03 S]
  constructor
  · exact (sum_times _ _ _ (S.high_outcome 0 _ h₁) (S.high_outcome 1 _ hc₁)).trans
      (sum_times _ _ _ (S.high_outcome 2 _ h₂) (S.high_outcome 3 _ hc₂)).symm
  · have h30 := S.high_outcome 4 _ hc₁
    have h31 : S.left 3 1 * (1 - (1 - S.c₁)) = S.left 3 1 := by
      rw [sub_sub_cancel]
      exact S.high_outcome 5 _ h₁
    exact (sum_times _ _ _ h30 h31).trans
      (sum_times _ _ _ (S.high_outcome 6 _ h₂) (S.high_outcome 7 _ hc₂)).symm


end LalondeSix
