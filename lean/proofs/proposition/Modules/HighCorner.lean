import HighMasks

open Matrix

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem centered_commute {R : Type*} [Ring R] (X Y : R)
    (h : X * Y = Y * X) : (2*X-1)*(2*Y-1) = (2*Y-1)*(2*X-1) := by
  calc
    _ = 4*(X*Y)-2*X-2*Y+1 := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

private theorem corner_mul {R : Type*} [Ring R] (H X Y : R)
    (hH : H*H=H) (hX : X*H=H*X) : (H*X)*(H*Y)=H*(X*Y) := by
  calc
    _ = H*(X*H)*Y := by noncomm_ring
    _ = H*(H*X)*Y := by rw [hX]
    _ = (H*H)*(X*Y) := by noncomm_ring
    _ = _ := by rw [hH]

private theorem central_mask {R : Type*} [Ring R] (H X : R) (h : X*H=H*X) :
    (2*X-1)*H=H*(2*X-1) := by
  calc
    _ = 2*(X*H)-H := by noncomm_ring
    _ = 2*(H*X)-H := by rw [h]
    _ = _ := by noncomm_ring

theorem Strategy.high_corner (S : Strategy (A := A) (B := B)) :
    S.highR * S.highS = S.highS * S.highR ∧
    S.highR' * S.highS' = S.highS' * S.highR' ∧
    S.highR * S.highS = S.highSpace * (1-2*S.c₁) ∧
    S.highR' * S.highS' = S.highSpace * (1-2*S.c₂) := by
  let H := S.highSpace
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := S.highMasks
  obtain ⟨r,s,r',s'⟩ := S.highCentered
  have hf₁ := central_mask H S.f₁ (h₂.trans h₁.symm)
  have hg₁ := central_mask H S.g₁ (h₄.trans h₃.symm)
  have hf₂ : (1-2*S.f₂)*H=H*(1-2*S.f₂) := by
    rw [← neg_sub (2*S.f₂) 1, neg_mul, mul_neg, central_mask H _ (h₆.trans h₅.symm)]
  have hg₂ := central_mask H S.g₂ (h₈.trans h₇.symm)
  have hp : (1-2*S.f₂)*(2*S.g₂-1) = (2*S.g₂-1)*(1-2*S.f₂) := by
    rw [← neg_sub (2*S.f₂) 1, neg_mul, mul_neg, centered_commute S.f₂ S.g₂ S.commute₂]
  rw [r,s,r',s', corner_mul H _ _ S.highSpace_sq hf₁, corner_mul H _ _ S.highSpace_sq hg₁,
    corner_mul H _ _ S.highSpace_sq hf₂, corner_mul H _ _ S.highSpace_sq hg₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [centered_commute _ _ S.commute₁]
  · rw [hp]
  · unfold Strategy.c₁
    noncomm_ring
  · unfold Strategy.c₂
    noncomm_ring

private theorem row_flip {R : Type*} [Ring R] (D H X Y : R)
    (hD : D*H=D) (h : D*(1-X)=D*Y) :
    D*(H*(1-2*Y)) = -(D*(H*(1-2*X))) := by
  have he : D*X+D*Y=D := by
    rw [mul_sub, mul_one] at h
    rw [← h]
    abel
  calc
    D*(H*(1-2*Y)) = D*(1-2*Y) := by rw [← mul_assoc, hD]
    _ = (D*X+D*Y)-(D*Y+D*Y) := by
      rw [show D*(1-2*Y)=D-(D*Y+D*Y) by noncomm_ring]
      exact congrArg (fun a => a-(D*Y+D*Y)) he.symm
    _ = -((D*X+D*Y)-(D*X+D*X)) := by abel
    _ = -(D*(1-2*X)) := by
      rw [show D*(1-2*X)=D-(D*X+D*X) by noncomm_ring]
      exact congrArg (fun a => -(a-(D*X+D*X))) he
    _ = _ := by rw [← mul_assoc, hD]

theorem Strategy.high_product_rows (S : Strategy (A := A) (B := B)) :
    (S.projA 0+S.projA 3)*(S.highR'*S.highS') =
      -((S.projA 0+S.projA 3)*(S.highR*S.highS)) ∧
    (S.projA 1+S.projA 2)*(S.highR'*S.highS') =
      (S.projA 1+S.projA 2)*(S.highR*S.highS) := by
  let D := S.projA 0+S.projA 3
  let O := S.projA 1+S.projA 2
  have hD : D*S.highSpace=D := by
    unfold D
    rw [Matrix.add_mul,(S.highSpace_coord 0).2,(S.highSpace_coord 3).2,
      (S.highSpace_coord 0).1,(S.highSpace_coord 3).1]
    rfl
  have hO : O*S.highSpace=O := by
    unfold O
    rw [Matrix.add_mul,(S.highSpace_coord 1).2,(S.highSpace_coord 2).2,
      (S.highSpace_coord 1).1,(S.highSpace_coord 2).1]
    rfl
  have h := S.high_corner
  have rows := S.high_constraints
  change D*(S.highR'*S.highS') = -(D*(S.highR*S.highS)) ∧
    O*(S.highR'*S.highS') = O*(S.highR*S.highS)
  rw [h.2.2.1,h.2.2.2]
  refine ⟨row_flip D S.highSpace S.c₁ S.c₂ hD rows.2, ?_⟩
  simp only [← Matrix.mul_assoc, hO]
  calc
    O*(1-2*S.c₂) = O-2*(O*S.c₂) := by noncomm_ring
    _ = O-2*(O*S.c₁) := by rw [rows.1]
    _ = _ := by noncomm_ring


end LalondeSix
