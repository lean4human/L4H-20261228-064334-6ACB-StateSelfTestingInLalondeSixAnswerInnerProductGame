import HighCorner
import HighExchange

open Matrix

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Strategy.highZ₁ (S : Strategy (A := A) (B := B)) := S.highPair 0 - S.highPair 1
def Strategy.highZ₂ (S : Strategy (A := A) (B := B)) := S.highPair 2 - S.highPair 3

private theorem sum_diff_sq {R : Type*} [Ring R] (p q : R)
    (hpq : p*q=0) (hqp : q*p=0) :
    (p+q)*(p+q)=p*p+q*q ∧ (p-q)*(p-q)=p*p+q*q := by
  constructor
  · rw [add_mul, mul_add, mul_add, hpq, hqp, add_zero, zero_add]
  · rw [sub_mul, mul_sub, mul_sub, hpq, hqp, sub_zero, zero_sub, sub_neg_eq_add]

private theorem row_difference {R : Type*} [Ring R] (P Q x y : R)
    (hx : P*x=x) (hy : Q*y=y) (hxy : P*y=0) (hyx : Q*x=0) :
    (P-Q)*(x+y)=x-y := by
  rw [sub_mul, mul_add, mul_add, hx, hy, hxy, hyx, add_zero, zero_add]

private theorem Strategy.high_pair_sums (S : Strategy (A := A) (B := B)) :
    S.highPair 0 + S.highPair 1 = S.highSpace ∧
    S.highPair 2 + S.highPair 3 = S.highSpace := by
  refine ⟨rfl, ?_⟩
  change (S.projA 0 + S.projA 2) + (S.projA 1 + S.projA 3) =
    (S.projA 0 + S.projA 1) + (S.projA 2 + S.projA 3)
  abel

theorem Strategy.high_prime_signs (S : Strategy (A := A) (B := B)) :
    S.highR'=S.highZ₁*S.highR ∧ S.highS'=S.highZ₂*S.highS := by
  constructor
  · exact (row_difference _ _ _ _ (S.highDiff_properties 0).2.2.2.1
      (S.highDiff_properties 1).2.2.2.1
      (S.highPair_diff_disjoint 0 1 (by decide)) (S.highPair_diff_disjoint 1 0 (by decide))).symm
  · exact (row_difference _ _ _ _ (S.highDiff_properties 2).2.2.2.1
      (S.highDiff_properties 3).2.2.2.1
      (S.highPair_diff_disjoint 2 3 (by decide)) (S.highPair_diff_disjoint 3 2 (by decide))).symm

theorem Strategy.high_reflection_squares (S : Strategy (A := A) (B := B)) :
    S.highR*S.highR=S.highSpace ∧ S.highR'*S.highR'=S.highSpace ∧
    S.highS*S.highS=S.highSpace ∧ S.highS'*S.highS'=S.highSpace := by
  have h1 := sum_diff_sq (S.highDiff 0) (S.highDiff 1)
    (S.highDiff_disjoint 0 1 (by decide)) (S.highDiff_disjoint 1 0 (by decide))
  have h2 := sum_diff_sq (S.highDiff 2) (S.highDiff 3)
    (S.highDiff_disjoint 2 3 (by decide)) (S.highDiff_disjoint 3 2 (by decide))
  rw [(S.highDiff_properties 0).2.2.1, (S.highDiff_properties 1).2.2.1,
    S.high_pair_sums.1] at h1
  rw [(S.highDiff_properties 2).2.2.1, (S.highDiff_properties 3).2.2.1,
    S.high_pair_sums.2] at h2
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩

theorem Strategy.high_sign_products (S : Strategy (A := A) (B := B)) :
    S.highZ₁*S.highZ₁=S.highSpace ∧ S.highZ₂*S.highZ₂=S.highSpace ∧
    S.highZ₁*S.highZ₂=S.highZ₂*S.highZ₁ ∧
    S.highZ₁*S.highZ₂=(S.projA 0+S.projA 3)-(S.projA 1+S.projA 2) := by
  change
    ((S.projA 0+S.projA 1)-(S.projA 2+S.projA 3)) *
        ((S.projA 0+S.projA 1)-(S.projA 2+S.projA 3)) = S.highSpace ∧
    ((S.projA 0+S.projA 2)-(S.projA 1+S.projA 3)) *
        ((S.projA 0+S.projA 2)-(S.projA 1+S.projA 3)) = S.highSpace ∧
    ((S.projA 0+S.projA 1)-(S.projA 2+S.projA 3)) *
        ((S.projA 0+S.projA 2)-(S.projA 1+S.projA 3)) =
      ((S.projA 0+S.projA 2)-(S.projA 1+S.projA 3)) *
        ((S.projA 0+S.projA 1)-(S.projA 2+S.projA 3)) ∧
    ((S.projA 0+S.projA 1)-(S.projA 2+S.projA 3)) *
        ((S.projA 0+S.projA 2)-(S.projA 1+S.projA 3)) =
      (S.projA 0+S.projA 3)-(S.projA 1+S.projA 2)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, S.coord_mul,
    Strategy.highSpace]
  repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

theorem Strategy.high_anticommute (S : Strategy (A := A) (B := B)) :
    S.highR*S.highZ₂ = -(S.highZ₂*S.highR) ∧
    S.highS*S.highZ₁ = -(S.highZ₁*S.highS) := by
  let H := S.highSpace
  let r := S.highR
  let s := S.highS
  let z₁ := S.highZ₁
  let z₂ := S.highZ₂
  have hpair := S.high_prime_signs
  have hsq := S.high_reflection_squares
  have hz := S.high_sign_products
  have hc := S.high_corner
  have hD := S.high_product_rows
  have hrs : H*S.highR'=S.highR' ∧ H*S.highS'=S.highS' := by
    unfold H Strategy.highR' Strategy.highS'
    rw [Matrix.mul_sub, Matrix.mul_sub, (S.highDiff_space 0).1, (S.highDiff_space 1).1,
      (S.highDiff_space 2).1, (S.highDiff_space 3).1]
    exact ⟨rfl,rfl⟩
  have hflip : S.highR'*S.highS' = -(z₁*z₂*(r*s)) := by
    apply high_flip_from_rows (S.projA 0+S.projA 3) (S.projA 1+S.projA 2)
      (r*s) (S.highR'*S.highS') (z₁*z₂) _ hD.1 hD.2 hz.2.2.2.symm
    rw [show (S.projA 0+S.projA 3)+(S.projA 1+S.projA 2)=H by unfold H Strategy.highSpace; abel,
      ← Matrix.mul_assoc, hrs.1]
  have hR : H*r=r ∧ r*H=r := by
    unfold H r Strategy.highR
    rw [Matrix.mul_add, Matrix.add_mul, (S.highDiff_space 0).1, (S.highDiff_space 1).1,
      (S.highDiff_space 0).2, (S.highDiff_space 1).2]
    exact ⟨rfl,rfl⟩
  have hS : H*s=s ∧ s*H=s := by
    unfold H s Strategy.highS
    rw [Matrix.mul_add, Matrix.add_mul, (S.highDiff_space 2).1, (S.highDiff_space 3).1,
      (S.highDiff_space 2).2, (S.highDiff_space 3).2]
    exact ⟨rfl,rfl⟩
  have hZ₁ : H*z₁=z₁ ∧ z₁*H=z₁ := by
    unfold H z₁ Strategy.highZ₁
    rw [Matrix.mul_sub, Matrix.sub_mul, (S.highPair_space 0).1, (S.highPair_space 1).1,
      (S.highPair_space 0).2, (S.highPair_space 1).2]
    exact ⟨rfl,rfl⟩
  have hZ₂ : H*z₂=z₂ ∧ z₂*H=z₂ := by
    unfold H z₂ Strategy.highZ₂
    rw [Matrix.mul_sub, Matrix.sub_mul, (S.highPair_space 2).1, (S.highPair_space 3).1,
      (S.highPair_space 2).2, (S.highPair_space 3).2]
    exact ⟨rfl,rfl⟩
  apply high_exchanges_on H r s z₁ z₂ hsq.1 hsq.2.2.1 hz.1 hz.2.1
    hR.1 hR.2 hS.1 hS.2 hZ₁.1 hZ₁.2 hZ₂.1 hZ₂.2 hz.2.2.1 hc.1
  · rw [← hpair.1, ← hpair.2]
    exact hc.2.1
  · rw [← hpair.1, ← hpair.2]
    exact hflip


end LalondeSix
