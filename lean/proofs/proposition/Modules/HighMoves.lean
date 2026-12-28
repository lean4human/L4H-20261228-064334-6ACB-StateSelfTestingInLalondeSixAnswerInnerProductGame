import HighSigns

open Matrix

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem signed_anticommute {R : Type*} [Ring R] (X U V : R)
    (hX : X*V=-(V*X)) (hUV : U*V=V*U) :
    (U*X)*V=-(V*(U*X)) := by
  calc
    _ = U*(X*V) := by rw [mul_assoc]
    _ = -((U*V)*X) := by rw [hX, mul_neg, mul_assoc]
    _ = _ := by rw [hUV, mul_assoc]

theorem Strategy.high_prime_pair_swaps (S : Strategy (A := A) (B := B)) :
    S.highR'*S.highPair 2=S.highPair 3*S.highR' ∧
    S.highR'*S.highPair 3=S.highPair 2*S.highR' ∧
    S.highS'*S.highPair 0=S.highPair 1*S.highS' ∧
    S.highS'*S.highPair 1=S.highPair 0*S.highS' := by
  have h₁ : S.highR' * S.highSpace = S.highSpace * S.highR' := by
    unfold Strategy.highR'
    rw [Matrix.sub_mul, Matrix.mul_sub, (S.highDiff_space 0).1, (S.highDiff_space 0).2,
      (S.highDiff_space 1).1, (S.highDiff_space 1).2]
  have h₂ : S.highS' * S.highSpace = S.highSpace * S.highS' := by
    unfold Strategy.highS'
    rw [Matrix.sub_mul, Matrix.mul_sub, (S.highDiff_space 2).1, (S.highDiff_space 2).2,
      (S.highDiff_space 3).1, (S.highDiff_space 3).2]
  have sum₁ : S.highPair 0 + S.highPair 1 = S.highSpace := rfl
  have sum₂ : S.highPair 2 + S.highPair 3 = S.highSpace := by
    change (S.projA 0 + S.projA 2) + (S.projA 1 + S.projA 3) =
      (S.projA 0 + S.projA 1) + (S.projA 2 + S.projA 3)
    abel
  have ha := S.high_anticommute
  have hz := S.high_sign_products.2.2.1
  have hp := S.high_prime_signs
  have hr : S.highR'*S.highZ₂=-(S.highZ₂*S.highR') := by
    rw [hp.1]
    exact signed_anticommute _ _ _ ha.1 hz
  have hs : S.highS'*S.highZ₁=-(S.highZ₁*S.highS') := by
    rw [hp.2]
    exact signed_anticommute _ _ _ ha.2 hz.symm
  have hR := exchange_of_sum_difference S.highR' (S.highPair 2) (S.highPair 3)
    (by rw [sum₂]; exact h₁) hr
  have hS := exchange_of_sum_difference S.highS' (S.highPair 0) (S.highPair 1)
    (by rw [sum₁]; exact h₂) hs
  exact ⟨hR.1,hR.2,hS.1,hS.2⟩

private theorem pair_commutes (S : Strategy (A := A) (B := B)) (i j : Fin 4)
    (hij : S.highPair i * S.highDiff j = 0) :
    S.highPair i * (S.highDiff i - S.highDiff j) =
      (S.highDiff i - S.highDiff j) * S.highPair i := by
  have hh : (S.highPair i).IsHermitian :=
    (S.coordinates (highEnds i).1).2.1.add (S.coordinates (highEnds i).2).2.1
  have hj : S.highDiff j * S.highPair i = 0 := by
    simpa only [Matrix.conjTranspose_mul, hh.eq, (S.highDiff_properties j).1.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hij
  rw [Matrix.mul_sub, Matrix.sub_mul, (S.highDiff_properties i).2.2.2.1,
    (S.highDiff_properties i).2.2.2.2, hij, hj]

private theorem pair_fixed (S : Strategy (A := A) (B := B)) :
    S.highPair 0*S.highR'=S.highR'*S.highPair 0 ∧
    S.highPair 1*S.highR'=S.highR'*S.highPair 1 ∧
    S.highPair 2*S.highS'=S.highS'*S.highPair 2 ∧
    S.highPair 3*S.highS'=S.highS'*S.highPair 3 := by
  refine ⟨pair_commutes S 0 1 (S.highPair_diff_disjoint 0 1 (by decide)), ?_,
    pair_commutes S 2 3 (S.highPair_diff_disjoint 2 3 (by decide)), ?_⟩
  · change S.highPair 1 * (S.highDiff 0-S.highDiff 1) =
      (S.highDiff 0-S.highDiff 1) * S.highPair 1
    rw [← neg_sub (S.highDiff 1) (S.highDiff 0), mul_neg, neg_mul,
      pair_commutes S 1 0 (S.highPair_diff_disjoint 1 0 (by decide))]
  · change S.highPair 3 * (S.highDiff 2-S.highDiff 3) =
      (S.highDiff 2-S.highDiff 3) * S.highPair 3
    rw [← neg_sub (S.highDiff 3) (S.highDiff 2), mul_neg, neg_mul,
      pair_commutes S 3 2 (S.highPair_diff_disjoint 3 2 (by decide))]

private theorem cross_pairs (S : Strategy (A := A) (B := B)) (a b : Fin 2) :
    let i : Fin 4 := if a=0 then 0 else 1
    let j : Fin 4 := if b=0 then 2 else 3
    let k : Fin 6 := if a=0 then (if b=0 then 0 else 1) else (if b=0 then 2 else 3)
    S.highPair i*S.highPair j=S.projA k := by
  fin_cases a <;> fin_cases b <;> dsimp only
  all_goals
    simp only [Strategy.highPair, Matrix.add_mul, Matrix.mul_add, S.coord_mul]
    repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    simp [highEnds]

private theorem exchange_product {R : Type*} [Ring R] (X P Q P' Q' : R)
    (hp : X*P=P'*X) (hq : X*Q=Q'*X) : X*(P*Q)=(P'*Q')*X := by
  rw [← mul_assoc X P Q, hp, mul_assoc P' X Q, hq, ← mul_assoc P' Q' X]

theorem Strategy.high_coordinate_swaps (S : Strategy (A := A) (B := B)) :
    S.highR'*S.projA 0=S.projA 1*S.highR' ∧ S.highR'*S.projA 1=S.projA 0*S.highR' ∧
    S.highR'*S.projA 2=S.projA 3*S.highR' ∧ S.highR'*S.projA 3=S.projA 2*S.highR' ∧
    S.highS'*S.projA 0=S.projA 2*S.highS' ∧ S.highS'*S.projA 2=S.projA 0*S.highS' ∧
    S.highS'*S.projA 1=S.projA 3*S.highS' ∧ S.highS'*S.projA 3=S.projA 1*S.highS' := by
  obtain ⟨rr₀,rr₁,ss₀,ss₁⟩ := S.high_prime_pair_swaps
  obtain ⟨fr₀,fr₁,fs₀,fs₁⟩ := pair_fixed S
  have p0 : S.highPair 0*S.highPair 2=S.projA 0 := cross_pairs S 0 0
  have p1 : S.highPair 0*S.highPair 3=S.projA 1 := cross_pairs S 0 1
  have p2 : S.highPair 1*S.highPair 2=S.projA 2 := cross_pairs S 1 0
  have p3 : S.highPair 1*S.highPair 3=S.projA 3 := cross_pairs S 1 1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← p0, ← p1]; exact exchange_product _ _ _ _ _ fr₀.symm rr₀
  · rw [← p1, ← p0]; exact exchange_product _ _ _ _ _ fr₀.symm rr₁
  · rw [← p2, ← p3]; exact exchange_product _ _ _ _ _ fr₁.symm rr₀
  · rw [← p3, ← p2]; exact exchange_product _ _ _ _ _ fr₁.symm rr₁
  · rw [← p0, ← p2]; exact exchange_product _ _ _ _ _ ss₀ fs₀.symm
  · rw [← p2, ← p0]; exact exchange_product _ _ _ _ _ ss₁ fs₀.symm
  · rw [← p1, ← p3]; exact exchange_product _ _ _ _ _ ss₀ fs₁.symm
  · rw [← p3, ← p1]; exact exchange_product _ _ _ _ _ ss₁ fs₁.symm


end LalondeSix
