import BobGroups
import HighMasks
open Matrix
namespace LalondeSix
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (S : Strategy (A := A) (B := B))

theorem Strategy.sum_frameA : (∑ i, S.frameA i) = S.highSpace := by
  rw [Fin.sum_univ_four]
  change S.projA 0 + S.projA 1 + S.projA 2 + S.projA 3 =
    S.projA 0 + S.projA 1 + (S.projA 2 + S.projA 3)
  abel

theorem Strategy.frame_signs :
    firstSigns S.frameA * S.highR' = S.highR ∧
    secondSigns S.frameA * S.highS' = S.highS := by
  have z1 : firstSigns S.frameA = S.highPair 0 - S.highPair 1 := by
    change S.projA 0 + S.projA 1 - S.projA 2 - S.projA 3 =
      S.projA 0 + S.projA 1 - (S.projA 2 + S.projA 3)
    abel
  have z2 : secondSigns S.frameA = S.highPair 2 - S.highPair 3 := by
    change S.projA 0 - S.projA 1 + S.projA 2 - S.projA 3 =
      S.projA 0 + S.projA 2 - (S.projA 1 + S.projA 3)
    abel
  have aux (i j : Fin 4) (a : S.highPair i * S.highDiff j = 0)
      (b : S.highPair j * S.highDiff i = 0) :
      (S.highPair i - S.highPair j) * (S.highDiff i - S.highDiff j) =
        S.highDiff i + S.highDiff j := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a, b,
      (S.highDiff_properties i).2.2.2.1, (S.highDiff_properties j).2.2.2.1]
    abel
  rw [z1,z2]
  exact ⟨aux 0 1 (S.highPair_diff_disjoint 0 1 (Or.inl ⟨rfl,rfl⟩))
    (S.highPair_diff_disjoint 1 0 (Or.inr (Or.inl ⟨rfl,rfl⟩))),
    aux 2 3 (S.highPair_diff_disjoint 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    (S.highPair_diff_disjoint 3 2 (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))⟩

theorem Strategy.source_actions (ha : HighFrame S.frameA S.highR' S.highS') (y : Fin 2) :
    RowAction (highRow S.frameA S.highR' S.highS') (S.sourceE y) (highF y) ∧
    RowAction (highRow S.frameA S.highR' S.highS') (S.sourceF y) (highG y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := S.highCentered
  constructor
  · apply ha.first_action
    · rw [S.sum_frameA,S.frame_signs.1]
      exact h₁
    · rw [S.sum_frameA]
      exact h₃
  · apply ha.second_action
    · rw [S.sum_frameA,S.frame_signs.2]
      exact h₂
    · rw [S.sum_frameA]
      exact h₄

theorem Strategy.source_low (y b : Fin 2) :
    (1-S.highSpace) *
      ((if y = 1 ∧ b = 1 then S.sourceE y else 1 - S.sourceE y) *
      (if y = 0 ∧ b = 0 then S.sourceF y else 1 - S.sourceF y)) =
        S.projA (lowLabel b) := by
  have hc : 1-S.highSpace = S.projA 4 + S.projA 5 := by rw [S.highSpace_eq]; abel
  obtain ⟨a,_,c,_,d,_,f,_⟩ := S.highMasks
  have m := low_masks S.highSpace (S.projA 4) (S.projA 5) S.sourceE S.sourceF hc
    (by change (1-S.highSpace) * S.f₁ = 0; rw [Matrix.sub_mul, Matrix.one_mul, a, sub_self])
    (by change (1-S.highSpace) * S.g₁ = _; rw [Matrix.sub_mul, Matrix.one_mul, c]; abel)
    (by change (1-S.highSpace) * S.f₂ = _; rw [Matrix.sub_mul, Matrix.one_mul, d]; abel)
    (by change (1-S.highSpace) * S.g₂ = 0; rw [Matrix.sub_mul, Matrix.one_mul, f, sub_self])
    (by rw [Matrix.mul_sub, Matrix.mul_one, (S.highSpace_coord 4).2, (S.highSpace_coord 4).1]
        exact sub_zero _)
    (by rw [Matrix.mul_sub, Matrix.mul_one, (S.highSpace_coord 5).2, (S.highSpace_coord 5).1]
        exact sub_zero _) y b
  refine m.trans ?_
  fin_cases b <;> rfl

end
end LalondeSix
