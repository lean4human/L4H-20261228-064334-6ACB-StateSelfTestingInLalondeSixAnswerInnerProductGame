import BobSector

open Matrix
namespace LalondeSix
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (S : Strategy (A := A) (B := B))

theorem Strategy.group_low (y b : Fin 2) :
    (1 - ∑ i, S.frameB i) * S.rightCoarse (lineQ y) (lowMask b) =
      S.right 0 (lowLabel b) := by
  have h : S.matching S.highSpace (∑ i, S.frameB i) := by
    rw [← S.sum_frameA]
    unfold Strategy.matching
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => S.frame_match i)
  have h₁ : S.matching
      (if y = 1 ∧ b = 1 then S.sourceE y else 1 - S.sourceE y)
      (if y = 1 ∧ b = 1 then S.lineE y else 1 - S.lineE y) := by
    split
    · exact S.lineE_match y
    · exact S.matching_compl (S.lineE_match y)
  have h₂ : S.matching
      (if y = 0 ∧ b = 0 then S.sourceF y else 1 - S.sourceF y)
      (if y = 0 ∧ b = 0 then S.lineF y else 1 - S.lineF y) := by
    split
    · exact S.lineF_match y
    · exact S.matching_compl (S.lineF_match y)
  have p := S.matching_mul (S.matching_compl h) (S.matching_mul h₁ h₂)
  rw [S.source_low, S.line_group] at p
  have q : S.projA (lowLabel b) * S.state = S.state * S.right 0 (lowLabel b) :=
    (S.coordinates _).1
  apply sub_eq_zero.mp
  apply S.faithfulRight
  unfold Strategy.matching at p
  rw [Matrix.mul_sub, ← p, q, sub_self]

/-- The actual Bob group 23 or 45 is the sum of the rational high line and the
matching low projection. The equality uses the original six-answer labels. -/
theorem Strategy.bob_projection {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS')
    (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v)
    (y b : Fin 2) :
    S.rightCoarse (lineQ y) (lowMask b) =
      (highCombo S.frameB u v (highLine y b))ᴴ * highCombo S.frameB u v (highLine y b)
        + S.right 0 (lowLabel b) := by
  have m := high_row_match S.state (S.frame_match 0) mu mv
  have a := S.source_actions ha y
  exact S.group_decompose hb y b
    (RowAction.transfer S.state S.faithfulRight m (S.lineE_match y) a.1)
    (RowAction.transfer S.state S.faithfulRight m (S.lineF_match y) a.2)
    (S.group_low y b)

end
end LalondeSix
