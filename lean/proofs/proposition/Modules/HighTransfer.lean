import HighMoves

open Matrix
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem right_unique (S : Strategy (A := A) (B := B))
    {L : Matrix A A ℂ} {R T : Matrix B B ℂ} (hr : S.matching L R) (ht : S.matching L T) :
    R=T := by
  apply sub_eq_zero.mp
  apply S.faithfulRight
  unfold Strategy.matching at hr ht
  rw [Matrix.mul_sub, ← hr, ← ht, sub_self]

private theorem matched_sub (S : Strategy (A := A) (B := B))
    {L M : Matrix A A ℂ} {R T : Matrix B B ℂ} (hr : S.matching L R) (ht : S.matching M T) :
    S.matching (L-M) (R-T) := by
  unfold Strategy.matching at *
  rw [Matrix.sub_mul, Matrix.mul_sub, hr, ht]

def Strategy.highSpaceB (S : Strategy (A := A) (B := B)) :=
  S.right 0 0 + S.right 0 1 + (S.right 0 2 + S.right 0 3)

theorem Strategy.match_highSpace (S : Strategy (A := A) (B := B)) :
    S.matching S.highSpace S.highSpaceB :=
  S.matching_add (S.matching_add (S.coordinates 0).1 (S.coordinates 1).1)
    (S.matching_add (S.coordinates 2).1 (S.coordinates 3).1)

def Strategy.highRB (S : Strategy (A := A) (B := B)) :=
  S.highSpaceB * (1-(S.rightCoarse 2 49 + S.rightCoarse 2 49))

def Strategy.highSB (S : Strategy (A := A) (B := B)) :=
  S.highSpaceB * (S.rightCoarse 2 3 + S.rightCoarse 2 3-1)

theorem Strategy.match_high_prime (S : Strategy (A := A) (B := B)) :
    S.matching S.highR' S.highRB ∧ S.matching S.highS' S.highSB := by
  have hf : S.matching S.f₂ (S.rightCoarse 2 49) := (S.table_match 16).2.2
  have hg : S.matching S.g₂ (S.rightCoarse 2 3) := (S.table_match 17).2.2
  have h₁ : S.matching (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) := by
    unfold Strategy.matching
    simp
  obtain ⟨_,_,hr,hs⟩ := S.highCentered
  rw [hr,hs]
  simp only [two_mul]
  exact ⟨S.matching_mul S.match_highSpace (matched_sub S h₁ (S.matching_add hf hf)),
    S.matching_mul S.match_highSpace (matched_sub S (S.matching_add hg hg) h₁)⟩

private theorem highSpaceB_hermitian (S : Strategy (A := A) (B := B)) :
    S.highSpaceB.IsHermitian :=
  ((S.right_pos 0 0).isHermitian.add (S.right_pos 0 1).isHermitian).add
    ((S.right_pos 0 2).isHermitian.add (S.right_pos 0 3).isHermitian)

private theorem hermitian_of_corner (S : Strategy (A := A) (B := B))
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (hXY : S.matching X Y)
    (h : S.highSpace*X=X*S.highSpace) (hY : Y.IsHermitian) :
    (S.highSpaceB*Y).IsHermitian := by
  have hc : S.highSpaceB*Y=Y*S.highSpaceB := by
    apply right_unique S (S.matching_mul S.match_highSpace hXY)
    rw [h]
    exact S.matching_mul hXY S.match_highSpace
  change (S.highSpaceB*Y)ᴴ = _
  rw [Matrix.conjTranspose_mul, (highSpaceB_hermitian S).eq, hY.eq, hc]

theorem Strategy.high_prime_hermitian (S : Strategy (A := A) (B := B)) :
    S.highR'.IsHermitian ∧ S.highS'.IsHermitian ∧
    S.highRB.IsHermitian ∧ S.highSB.IsHermitian := by
  have h₂ : (1 : Matrix B B ℂ).IsHermitian := Matrix.isHermitian_one
  have hm := S.highMasks
  have hf : S.matching S.f₂ (S.rightCoarse 2 49) := (S.table_match 16).2.2
  have hg : S.matching S.g₂ (S.rightCoarse 2 3) := (S.table_match 17).2.2
  have hu : S.matching (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) := by
    unfold Strategy.matching
    simp
  have hfb : (S.rightCoarse 2 49).IsHermitian := coarse_hermitian _ _ (S.right_pos 2)
  have hgb : (S.rightCoarse 2 3).IsHermitian := coarse_hermitian _ _ (S.right_pos 2)
  refine ⟨(S.highDiff_properties 0).1.sub (S.highDiff_properties 1).1,
    (S.highDiff_properties 2).1.sub (S.highDiff_properties 3).1, ?_, ?_⟩
  · have hx : S.highSpace * (1-(S.f₂+S.f₂)) = (1-(S.f₂+S.f₂))*S.highSpace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hm.2.2.2.2.1, hm.2.2.2.2.2.1]
    exact hermitian_of_corner S _ _ (matched_sub S hu (S.matching_add hf hf)) hx
      (h₂.sub (hfb.add hfb))
  · have hx : S.highSpace * (S.g₂+S.g₂-1) = (S.g₂+S.g₂-1)*S.highSpace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]
    exact hermitian_of_corner S _ _ (matched_sub S (S.matching_add hg hg) hu) hx
      ((hgb.add hgb).sub h₂)

theorem Strategy.high_prime_right_squares (S : Strategy (A := A) (B := B)) :
    S.highRB*S.highRB=S.highSpaceB ∧ S.highSB*S.highSB=S.highSpaceB :=
  ⟨right_unique S (S.high_reflection_squares.2.1 ▸
    S.matching_mul S.match_high_prime.1 S.match_high_prime.1) S.match_highSpace,
   right_unique S (S.high_reflection_squares.2.2.2 ▸
    S.matching_mul S.match_high_prime.2 S.match_high_prime.2) S.match_highSpace⟩

private theorem move_right (S : Strategy (A := A) (B := B)) {X : Matrix A A ℂ}
    {Y : Matrix B B ℂ} (h : S.matching X Y) (i j : Fin 6)
    (hmove : X*S.projA i=S.projA j*X) : Y*S.right 0 i=S.right 0 j*Y :=
  right_unique S (hmove ▸ S.matching_mul h (S.coordinates i).1)
    (S.matching_mul (S.coordinates j).1 h)

theorem Strategy.high_coordinate_swaps_right (S : Strategy (A := A) (B := B)) :
    S.highRB*S.right 0 0=S.right 0 1*S.highRB ∧ S.highRB*S.right 0 1=S.right 0 0*S.highRB ∧
    S.highRB*S.right 0 2=S.right 0 3*S.highRB ∧ S.highRB*S.right 0 3=S.right 0 2*S.highRB ∧
    S.highSB*S.right 0 0=S.right 0 2*S.highSB ∧ S.highSB*S.right 0 2=S.right 0 0*S.highSB ∧
    S.highSB*S.right 0 1=S.right 0 3*S.highSB ∧ S.highSB*S.right 0 3=S.right 0 1*S.highSB := by
  obtain ⟨r0,r1,r2,r3,s0,s2,s1,s3⟩ := S.high_coordinate_swaps
  obtain ⟨hR,hS⟩ := S.match_high_prime
  exact ⟨move_right S hR 0 1 r0, move_right S hR 1 0 r1, move_right S hR 2 3 r2,
    move_right S hR 3 2 r3, move_right S hS 0 2 s0, move_right S hS 2 0 s2,
    move_right S hS 1 3 s1, move_right S hS 3 1 s3⟩

theorem Strategy.high_prime_right_commute (S : Strategy (A := A) (B := B)) :
    S.highRB*S.highSB=S.highSB*S.highRB :=
  right_unique S (S.high_corner.2.1 ▸ S.matching_mul S.match_high_prime.1 S.match_high_prime.2)
    (S.matching_mul S.match_high_prime.2 S.match_high_prime.1)


end LalondeSix
