import HighConstraints
import BinaryTests

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def pairRow : Fin 4 → Fin 18 := ![0, 1, 6, 7]
private def splitRow : Fin 4 → Fin 18 := ![14, 14, 15, 15]
private def selectedAnswer : Fin 4 → Fin 6 := ![1, 2, 3, 4]
private def otherAnswer : Fin 4 → Fin 6 := ![0, 3, 2, 5]

private theorem question_eq (i : Fin 4) : (agreements (pairRow i)).1 = (agreements (splitRow i)).1 := by
  fin_cases i <;> decide

private theorem answer_intersection (i : Fin 4) :
    labels (agreements (pairRow i)).2.2.1 ∩ labels (agreements (splitRow i)).2.2.1 =
      {selectedAnswer i} := by
  fin_cases i <;> decide

private theorem pair_set (i : Fin 4) :
    labels (agreements (pairRow i)).2.2.1 = {selectedAnswer i, otherAnswer i} := by
  fin_cases i <;> decide

private theorem distinct_answers (i : Fin 4) : selectedAnswer i ≠ otherAnswer i := by
  fin_cases i <;> decide

theorem Strategy.high_effects (S : Strategy (A := A) (B := B)) (i : Fin 4) :
    let x := (agreements (pairRow i)).1
    let e := S.left x (selectedAnswer i)
    let f := S.left x (otherAnswer i)
    ∃ R T, S.matching e R ∧ S.matching f T ∧ e * e = e ∧ f * f = f := by
  let x := (agreements (pairRow i)).1
  let p := labels (agreements (pairRow i)).2.2.1
  let t := labels (agreements (splitRow i)).2.2.1
  let E := coarse (S.left x) p
  let F := coarse (S.left x) t
  let R := S.rightCoarse (agreements (pairRow i)).2.1 (agreements (pairRow i)).2.2.2
  let T := S.rightCoarse (agreements (splitRow i)).2.1 (agreements (splitRow i)).2.2.2
  have hE : E * E = E ∧ R * R = R ∧ S.matching E R := S.table_match (pairRow i)
  have hF : F * F = F ∧ T * T = T ∧ S.matching F T := by
    have h := S.table_match (splitRow i)
    change S.leftCoarse (agreements (splitRow i)).1 (agreements (splitRow i)).2.2.1 *
        S.leftCoarse (agreements (splitRow i)).1 (agreements (splitRow i)).2.2.1 =
        S.leftCoarse (agreements (splitRow i)).1 (agreements (splitRow i)).2.2.1 ∧
        T * T = T ∧ S.matching
          (S.leftCoarse (agreements (splitRow i)).1 (agreements (splitRow i)).2.2.1) T at h
    rw [← question_eq i] at h
    exact h
  let e := S.left x (selectedAnswer i)
  let f := S.left x (otherAnswer i)
  have hprod : E * F = e := by
    change coarse (S.left x) p * coarse (S.left x) t = e
    rw [coarse_intersection _ _ _ (S.left_pos x) (S.left_sum x) hE.1]
    change coarse (S.left x) (labels (agreements (pairRow i)).2.2.1 ∩
      labels (agreements (splitRow i)).2.2.1) = e
    rw [answer_intersection]
    exact Finset.sum_singleton _ _
  have hcomm : F * E = E * F := by
    change coarse (S.left x) t * coarse (S.left x) p =
      coarse (S.left x) p * coarse (S.left x) t
    rw [coarse_intersection _ _ _ (S.left_pos x) (S.left_sum x) hE.1,
      coarse_intersection _ _ _ (S.left_pos x) (S.left_sum x) hF.1, Finset.inter_comm]
  have h₁ : S.matching e (R * T) := hprod ▸ S.matching_mul hE.2.2 hF.2.2
  have he : e * e = e := by
    rw [← hprod]
    calc
      (E*F)*(E*F) = E*((F*E)*F) := by simp only [Matrix.mul_assoc]
      _ = (E*E)*(F*F) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = E*F := by rw [hE.1, hF.1]
  have hsum : E = e + f := by
    change coarse (S.left x) (labels (agreements (pairRow i)).2.2.1) = e+f
    rw [pair_set]
    exact Finset.sum_pair (distinct_answers i)
  have h₂ : S.matching f (R - R*T) := by
    unfold Strategy.matching at *
    rw [Matrix.mul_sub, ← hE.2.2, ← h₁, hsum, Matrix.add_mul, add_sub_cancel_left]
  have hel : E * e = e := by rw [← hprod, ← Matrix.mul_assoc, hE.1]
  have her : e * E = e := by rw [← hprod, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc E E F, hE.1]
  have hf : f*f=f := by
    have he' : f = E-e := by rw [hsum, add_sub_cancel_left]
    calc
      f*f = (E-e)*(E-e) := by rw [he']
      _ = E-e := by simp only [Matrix.mul_sub, Matrix.sub_mul, hE.1, hel, her, he, sub_self, sub_zero]
      _ = f := he'.symm
  exact ⟨R*T, R-R*T, h₁, h₂, he, hf⟩


end LalondeSix
