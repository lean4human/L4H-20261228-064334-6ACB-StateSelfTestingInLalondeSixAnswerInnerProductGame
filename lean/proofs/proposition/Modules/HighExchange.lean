import Mathlib

open Matrix

namespace LalondeSix

theorem high_flip_from_rows {R : Type*} [Ring R] (D O X Y Z : R)
    (hyp : (D+O)*Y = Y) (hD : D*Y = -(D*X)) (hO : O*Y = O*X) (hZ : D-O=Z) :
    Y = -(Z*X) := by
  calc
    Y = (D+O)*Y := hyp.symm
    _ = -(D*X) + O*X := by rw [add_mul, hD, hO]
    _ = -((D-O)*X) := by rw [sub_mul]; abel
    _ = _ := by rw [hZ]

theorem high_exchanges_on {R : Type*} [Ring R] (H r s z₁ z₂ : R)
    (hr : r*r=H) (hs : s*s=H) (hz₁ : z₁*z₁=H) (hz₂ : z₂*z₂=H)
    (rleft : H*r=r) (rright : r*H=r) (sleft : H*s=s) (sright : s*H=s)
    (z₁left : H*z₁=z₁) (z₁right : z₁*H=z₁)
    (z₂left : H*z₂=z₂) (z₂right : z₂*H=z₂)
    (hz : z₁*z₂=z₂*z₁) (hcomm : r*s=s*r)
    (hprime : (z₁*r)*(z₂*s)=(z₂*s)*(z₁*r))
    (hflip : (z₁*r)*(z₂*s)=-(z₁*z₂*(r*s))) :
    r*z₂ = -(z₂*r) ∧ s*z₁ = -(z₁*s) := by
  constructor
  · calc
      r*z₂ = z₁*((z₁*r)*(z₂*s))*s := by
        rw [show z₁*((z₁*r)*(z₂*s))*s = ((z₁*z₁)*r)*(z₂*(s*s)) by noncomm_ring,
          hz₁, hs, rleft, z₂right]
      _ = -(z₂*r) := by
        rw [hflip]
        calc
          _ = -(((z₁*z₁)*z₂)*(r*(s*s))) := by noncomm_ring
          _ = _ := by rw [hz₁, hs, z₂left, rright]
  · calc
      s*z₁ = z₂*((z₂*s)*(z₁*r))*r := by
        rw [show z₂*((z₂*s)*(z₁*r))*r = ((z₂*z₂)*s)*(z₁*(r*r)) by noncomm_ring,
          hz₂, hr, sleft, z₁right]
      _ = -(z₁*s) := by
        rw [← hprime, hflip, hz, hcomm]
        calc
          _ = -(((z₂*z₂)*z₁)*(s*(r*r))) := by noncomm_ring
          _ = _ := by rw [hz₂, hr, z₁left, sright]

theorem exchange_of_sum_difference {A : Type*} [Fintype A] (R P Q : Matrix A A ℂ)
    (hadd : R*(P+Q)=(P+Q)*R) (hsub : R*(P-Q)= -((P-Q)*R)) : R*P=Q*R ∧ R*Q=P*R := by
  rw [Matrix.mul_add, Matrix.add_mul] at hadd
  rw [Matrix.mul_sub, Matrix.sub_mul] at hsub
  have h₁ : R*P + R*P = Q*R + Q*R := calc
    _ = (R*P+R*Q) + (R*P-R*Q) := by abel
    _ = _ := by rw [hadd, hsub]; abel
  have h₂ : R*Q + R*Q = P*R + P*R := calc
    _ = (R*P+R*Q) - (R*P-R*Q) := by abel
    _ = _ := by rw [hadd, hsub]; abel
  refine ⟨?_, ?_⟩ <;> ext i j
  · have h := Matrix.ext_iff.mpr h₁ i j
    simp only [Matrix.add_apply] at h
    linear_combination (1/2 : ℂ) * h
  · have h := Matrix.ext_iff.mpr h₂ i j
    simp only [Matrix.add_apply] at h
    linear_combination (1/2 : ℂ) * h


end LalondeSix
