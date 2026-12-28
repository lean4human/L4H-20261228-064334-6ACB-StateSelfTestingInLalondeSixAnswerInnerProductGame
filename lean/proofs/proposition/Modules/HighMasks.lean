import HighGeometry

open Matrix Finset

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Strategy.highR (S : Strategy (A := A) (B := B)) := S.highDiff 0 + S.highDiff 1
def Strategy.highR' (S : Strategy (A := A) (B := B)) := S.highDiff 0 - S.highDiff 1
def Strategy.highS (S : Strategy (A := A) (B := B)) := S.highDiff 2 + S.highDiff 3
def Strategy.highS' (S : Strategy (A := A) (B := B)) := S.highDiff 2 - S.highDiff 3

theorem Strategy.highSpace_coord (S : Strategy (A := A) (B := B)) (i : Fin 6) :
    S.highSpace * S.projA i = (if i.val < 4 then S.projA i else 0) ∧
    S.projA i * S.highSpace = S.highSpace * S.projA i := by
  unfold Strategy.highSpace
  fin_cases i <;> simp only [Matrix.add_mul, Matrix.mul_add, S.coord_mul] <;>
    (repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]) <;>
    simp only [zero_add, add_zero] <;>
    exact ⟨by trivial, by trivial⟩

theorem Strategy.highSpace_sq (S : Strategy (A := A) (B := B)) :
    S.highSpace * S.highSpace = S.highSpace := by
  change S.highSpace * (S.projA 0 + S.projA 1 + (S.projA 2 + S.projA 3)) = _
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
  rw [(S.highSpace_coord 0).1, (S.highSpace_coord 1).1, (S.highSpace_coord 2).1,
    (S.highSpace_coord 3).1]
  rfl

omit [Fintype A] [DecidableEq A] in
private theorem coarse_two (E : Fin 6 → Matrix A A ℂ) (m : ℕ) (a b : Fin 6)
    (hm : labels m = {a,b}) (hab : a ≠ b) : coarse E (labels m) = E a + E b := by
  rw [coarse, hm, Finset.sum_pair hab]

omit [Fintype A] [DecidableEq A] in
private theorem coarse_three (E : Fin 6 → Matrix A A ℂ) (m : ℕ) (a b c : Fin 6)
    (hm : labels m = {a,b,c}) (ha : a ∉ ({b,c} : Finset (Fin 6))) (hb : b ≠ c) :
    coarse E (labels m) = E a + (E b + E c) := by
  rw [coarse, hm, Finset.sum_insert ha, Finset.sum_pair hb]

private theorem masks (S : Strategy (A := A) (B := B)) :
    S.f₁ = S.left 0 1 + S.left 0 2 ∧
    S.g₁ = S.projA 4 + (S.left 1 3 + S.left 1 4) ∧
    S.f₂ = S.left 0 0 + (S.left 0 2 + S.projA 5) ∧
    S.g₂ = S.left 1 3 + S.left 1 5 := by
  have h4 := S.base_row 4 (by decide)
  have h5 := S.base_row 3 (by decide)
  change coarse (S.left 1) (labels 1) = coarse S.projA (labels 16) at h4
  change coarse (S.left 0) (labels 32) = coarse S.projA (labels 32) at h5
  rw [show labels 1 = {0} by decide, show labels 16 = {4} by decide] at h4
  rw [show labels 32 = {5} by decide] at h5
  simp only [coarse, Finset.sum_singleton] at h4 h5
  refine ⟨coarse_two _ _ _ _ (by decide) (by decide), ?_, ?_,
    coarse_two _ _ _ _ (by decide) (by decide)⟩
  · change coarse (S.left 1) (labels 25) = _
    rw [coarse_three _ _ 0 3 4 (by decide) (by decide) (by decide), h4]
  · change coarse (S.left 0) (labels 37) = _
    rw [coarse_three _ _ 0 2 5 (by decide) (by decide) (by decide), h5]

theorem Strategy.highMasks (S : Strategy (A := A) (B := B)) :
    S.highSpace * S.f₁ = S.f₁ ∧ S.f₁ * S.highSpace = S.f₁ ∧
    S.highSpace * S.g₁ = S.g₁ - S.projA 4 ∧ S.g₁ * S.highSpace = S.g₁ - S.projA 4 ∧
    S.highSpace * S.f₂ = S.f₂ - S.projA 5 ∧ S.f₂ * S.highSpace = S.f₂ - S.projA 5 ∧
    S.highSpace * S.g₂ = S.g₂ ∧ S.g₂ * S.highSpace = S.g₂ := by
  obtain ⟨hf₁,hg₁,hf₂,hg₂⟩ := masks S
  have h0 := S.highEntry_space 0 true
  have h1 := S.highEntry_space 1 true
  have h2 := S.highEntry_space 2 true
  have h3 := S.highEntry_space 3 true
  have h4 := S.highEntry_space 0 false
  have h5 := S.highEntry_space 3 false
  change S.highSpace * S.left 0 1 = S.left 0 1 ∧ S.left 0 1 * S.highSpace = S.left 0 1 at h0
  change S.highSpace * S.left 0 2 = S.left 0 2 ∧ S.left 0 2 * S.highSpace = S.left 0 2 at h1
  change S.highSpace * S.left 1 3 = S.left 1 3 ∧ S.left 1 3 * S.highSpace = S.left 1 3 at h2
  change S.highSpace * S.left 1 4 = S.left 1 4 ∧ S.left 1 4 * S.highSpace = S.left 1 4 at h3
  change S.highSpace * S.left 0 0 = S.left 0 0 ∧ S.left 0 0 * S.highSpace = S.left 0 0 at h4
  change S.highSpace * S.left 1 5 = S.left 1 5 ∧ S.left 1 5 * S.highSpace = S.left 1 5 at h5
  rw [hf₁,hg₁,hf₂,hg₂]
  simp only [Matrix.add_mul, Matrix.mul_add, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2, h5.1, h5.2, (S.highSpace_coord 4).2, (S.highSpace_coord 5).2,
    (S.highSpace_coord 4).1, (S.highSpace_coord 5).1]
  change _ ∧ _ ∧ 0 + _ = _ ∧ 0 + _ = _ ∧ _ + (_ + 0) = _ ∧ _ + (_ + 0) = _ ∧ _ ∧ _
  exact ⟨by trivial, by trivial, by abel, by abel, by abel, by abel, by trivial, by trivial⟩

theorem Strategy.highCentered (S : Strategy (A := A) (B := B)) :
    S.highR = S.highSpace * (2*S.f₁-1) ∧
    S.highS = S.highSpace * (2*S.g₁-1) ∧
    S.highR' = S.highSpace * (1-2*S.f₂) ∧
    S.highS' = S.highSpace * (2*S.g₂-1) := by
  have h0 := S.highPair_sum 0
  have h1 := S.highPair_sum 1
  have h2 := S.highPair_sum 2
  have h3 := S.highPair_sum 3
  change S.left 0 1 + S.left 0 0 = S.projA 0 + S.projA 1 at h0
  change S.left 0 2 + S.left 0 3 = S.projA 2 + S.projA 3 at h1
  change S.left 1 3 + S.left 1 2 = S.projA 0 + S.projA 2 at h2
  change S.left 1 4 + S.left 1 5 = S.projA 1 + S.projA 3 at h3
  have hr : S.highSpace = (S.left 0 1 + S.left 0 0) + (S.left 0 2 + S.left 0 3) := by
    rw [h0,h1]
    rfl
  have hs : S.highSpace = (S.left 1 3 + S.left 1 2) + (S.left 1 4 + S.left 1 5) := by
    rw [h2,h3,Strategy.highSpace]
    abel
  obtain ⟨hf₁,_,hg₁,_,hf₂,_,hg₂,_⟩ := S.highMasks
  obtain ⟨mf₁,mg₁,mf₂,mg₂⟩ := masks S
  have expand (E : Matrix A A ℂ) :
      S.highSpace * (2 * E - 1) =
        S.highSpace * E + S.highSpace * E - S.highSpace := by noncomm_ring
  have expand' (E : Matrix A A ℂ) :
      S.highSpace * (1 - 2 * E) =
        S.highSpace - (S.highSpace * E + S.highSpace * E) := by noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expand,hf₁,mf₁,hr]
    change (S.left 0 1 - S.left 0 0) + (S.left 0 2 - S.left 0 3) = _
    abel
  · rw [expand,hg₁,mg₁,hs]
    change (S.left 1 3 - S.left 1 2) + (S.left 1 4 - S.left 1 5) = _
    abel
  · rw [expand',hf₂,mf₂,hr]
    change (S.left 0 1 - S.left 0 0) - (S.left 0 2 - S.left 0 3) = _
    abel
  · rw [expand,hg₂,mg₂,hs]
    change (S.left 1 3 - S.left 1 2) - (S.left 1 4 - S.left 1 5) = _
    abel


end LalondeSix
