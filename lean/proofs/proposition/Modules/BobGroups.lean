import HighBridge
import HighConstraints
import LowSector

open Matrix Finset
namespace LalondeSix
noncomputable section
def lineQ : Fin 2 → Fin 3 := ![1,2]
def fMask : Fin 2 → ℕ := ![3,49]
def gMask : Fin 2 → ℕ := ![13,3]
def lowMask : Fin 2 → ℕ := ![12,48]
def lowLabel : Fin 2 → Fin 6 := ![4,5]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (S : Strategy (A := A) (B := B))

def Strategy.lineE (y : Fin 2) := S.rightCoarse (lineQ y) (fMask y)
def Strategy.lineF (y : Fin 2) := S.rightCoarse (lineQ y) (gMask y)
def Strategy.sourceE : Fin 2 → Matrix A A ℂ := ![S.f₁,S.f₂]
def Strategy.sourceF : Fin 2 → Matrix A A ℂ := ![S.g₁,S.g₂]

theorem Strategy.lineE_match (y : Fin 2) : S.matching (S.sourceE y) (S.lineE y) := by
  fin_cases y
  · exact (S.table_match 14).2.2
  · exact (S.table_match 16).2.2

theorem Strategy.lineF_match (y : Fin 2) : S.matching (S.sourceF y) (S.lineF y) := by
  fin_cases y
  · exact (S.table_match 15).2.2
  · exact (S.table_match 17).2.2

private theorem mask_identity (y b : Fin 2) :
    (if y = 1 ∧ b = 1 then labels (fMask y) else (labels (fMask y))ᶜ) ∩
    (if y = 0 ∧ b = 0 then labels (gMask y) else (labels (gMask y))ᶜ) =
    labels (lowMask b) := by
  fin_cases y <;> fin_cases b <;> decide

theorem Strategy.line_group (y b : Fin 2) :
    (if y = 1 ∧ b = 1 then S.lineE y else 1 - S.lineE y) *
    (if y = 0 ∧ b = 0 then S.lineF y else 1 - S.lineF y) =
    S.rightCoarse (lineQ y) (lowMask b) := by
  have hep : S.lineE y * S.lineE y = S.lineE y := by
    fin_cases y
    · exact (S.table_match 14).2.1
    · exact (S.table_match 16).2.1
  let D := if y = 1 ∧ b = 1 then labels (fMask y) else (labels (fMask y))ᶜ
  let G := if y = 0 ∧ b = 0 then labels (gMask y) else (labels (gMask y))ᶜ
  have e : (if y = 1 ∧ b = 1 then S.lineE y else 1 - S.lineE y) =
      coarse (S.right (lineQ y)) D := by
    unfold D
    split
    · rfl
    · exact (coarse_compl _ _ (S.right_sum _)).symm
  have f : (if y = 0 ∧ b = 0 then S.lineF y else 1 - S.lineF y) =
      coarse (S.right (lineQ y)) G := by
    unfold G
    split
    · rfl
    · exact (coarse_compl _ _ (S.right_sum _)).symm
  have idp : coarse (S.right (lineQ y)) D * coarse (S.right (lineQ y)) D =
      coarse (S.right (lineQ y)) D := by
    rw [← e]
    split
    · exact hep
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hep, sub_self, sub_zero]
  have inter : D ∩ G = labels (lowMask b) := mask_identity y b
  rw [e, f, coarse_intersection _ _ _ (S.right_pos _) (S.right_sum _) idp, inter]
  rfl

theorem Strategy.group_decompose {u v : Matrix B B ℂ} (hb : HighFrame S.frameB u v)
    (y b : Fin 2) (he : RowAction (highRow S.frameB u v) (S.lineE y) (highF y))
    (hf : RowAction (highRow S.frameB u v) (S.lineF y) (highG y))
    (hlo : (1 - ∑ i, S.frameB i) * S.rightCoarse (lineQ y) (lowMask b) =
      S.right 0 (lowLabel b)) :
    S.rightCoarse (lineQ y) (lowMask b) =
      (highCombo S.frameB u v (highLine y b))ᴴ * highCombo S.frameB u v (highLine y b)
        + S.right 0 (lowLabel b) := by
  rw [← S.line_group y b] at hlo ⊢
  exact hb.line_and_low _ _ _ y b he hf hlo

end
end LalondeSix
