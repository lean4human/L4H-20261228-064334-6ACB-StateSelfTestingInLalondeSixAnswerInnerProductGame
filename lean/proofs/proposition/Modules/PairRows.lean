import BobProjection
import LowSupports
import ConditionalBlock
open Matrix
namespace LalondeSix
noncomputable section
variable {A B I M : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype M]
  [DecidableEq I] [DecidableEq M]

omit [Fintype A] [DecidableEq I] [DecidableEq M] in
theorem pair_initial (U : Matrix I A ℂ) (D : Matrix A M ℂ) :
    (fromRows U Dᴴ)ᴴ * fromRows U Dᴴ = Uᴴ * U + D * Dᴴ := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_conjTranspose,
    fromCols_mul_fromRows]

omit [Fintype I] [Fintype M] in
theorem pair_final (U : Matrix I A ℂ) (D : Matrix A M ℂ)
    (hU : U * Uᴴ = 1) (hD : Dᴴ * D = 1) (hzero : U * D = 0) :
    fromRows U Dᴴ * (fromRows U Dᴴ)ᴴ = 1 := by
  have hz := congrArg conjTranspose hzero
  rw [conjTranspose_mul, conjTranspose_zero] at hz
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_conjTranspose,
    fromRows_mul_fromCols, hU, hD, hzero, hz, fromBlocks_one]

omit [DecidableEq I] in
theorem HighFrame.thin_combo_initial {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
    (h : HighFrame P r s) (L : Matrix A I ℂ) (hp : L * Lᴴ = P 0) (w : Fin 4 → ℚ) :
    (Lᴴ * highCombo P r s w)ᴴ * (Lᴴ * highCombo P r s w) =
      (highCombo P r s w)ᴴ * highCombo P r s w := by
  have hc : P 0 * highCombo P r s w = highCombo P r s w := by
    simp only [highCombo, Matrix.mul_sum, Matrix.mul_smul, h.row_left]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc L Lᴴ, hp, hc]


theorem high_ne_low (i : Fin 4) (b : Fin 2) : highLabel i ≠ lowLabel b := by
  fin_cases b <;> intro h
  · have h' : i.val = 4 := congrArg Fin.val h
    omega
  · have h' : i.val = 5 := congrArg Fin.val h
    omega

variable [DecidableEq A] [DecidableEq B] (S : Strategy (A := A) (B := B))
  {u v : Matrix B B ℂ}

theorem Strategy.lowA_rows (ha : HighFrame S.frameA S.highR' S.highS')
    (L : Matrix A I ℂ) (D : Matrix A M ℂ) (b : Fin 2)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = S.projA 0)
    (hd : Dᴴ * D = 1) (hpd : D * Dᴴ = S.projA (lowCoordinate b)) (x : Fin 2) :
    let U := fromRows (Lᴴ * highRow S.frameA S.highR' S.highS' (aliceLine b x)) Dᴴ
    U * Uᴴ = 1 ∧ Uᴴ * U = S.lowPairA b x := by
  have ho (i : Fin 4) : S.frameA i * (D * Dᴴ) = 0 := by
    rw [hpd]
    exact S.left_orthogonal _ _ (high_ne_low i b)
  have hix : highLabel (aliceLine b x) = highLowA b x := by
    fin_cases b <;> fin_cases x <;> rfl
  dsimp only
  constructor
  · apply pair_final _ _ (ha.thin_final L hl hp _) hd
    rw [Matrix.mul_assoc, ha.drop_low D hd ho, Matrix.mul_zero]
  · rw [pair_initial, ha.thin_initial L hp, hpd, Strategy.frameA, hix]
    rfl

theorem Strategy.lowB_rows (ha : HighFrame S.frameA S.highR' S.highS')
    (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v)
    (K : Matrix B I ℂ) (F : Matrix B M ℂ) (b : Fin 2)
    (hk : Kᴴ * K = 1) (hq : K * Kᴴ = S.right 0 0)
    (hf : Fᴴ * F = 1) (hqf : F * Fᴴ = S.right 0 (lowCoordinate b)) (y : Fin 2) :
    let V := fromRows (Kᴴ * highCombo S.frameB u v (highLine y b)) Fᴴ
    V * Vᴴ = 1 ∧ Vᴴ * V = S.lowPairB b y := by
  have ho (i : Fin 4) : S.frameB i * (F * Fᴴ) = 0 := by
    rw [hqf]
    exact S.right_orthogonal _ _ (high_ne_low i b)
  have idx : S.lowPairB b y = S.rightCoarse (lineQ y) (lowMask b) := by
    fin_cases b <;> fin_cases y <;> rfl
  dsimp only
  constructor
  · apply pair_final _ _ (hb.thin_line K hk hq y b) hf
    rw [Matrix.mul_assoc, hb.drop_low_combo F hf ho, Matrix.mul_zero]
  · rw [pair_initial, hb.thin_combo_initial K hq, hqf, idx, S.bob_projection ha hb mu mv]
    rfl

end
end LalondeSix
