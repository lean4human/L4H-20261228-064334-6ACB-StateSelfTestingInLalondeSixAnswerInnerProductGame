import PairRows
import PairFaith
open Matrix
namespace LalondeSix
noncomputable section
variable {A B I J M N : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype M] [Fintype N] [DecidableEq A] [DecidableEq B]
  [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

omit [Fintype J] [Fintype N] [DecidableEq J] [DecidableEq N] in
theorem signed_block (T : Matrix I J ℂ) (W : Matrix M N ℂ) (b x y : Fin 2) :
    fromBlocks ((if x = b ∧ y = 1 then (1/2 : ℂ) else -1/2) • T) 0 0 W =
      if x = b ∧ y = 1 then diagonal (signs : I ⊕ M → ℂ) * minusState T W
      else minusState T W := by
  split
  · ext i j
    rw [diagonal_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [signs, minusState]
    ring
  · rfl

variable (S : Strategy (A := A) (B := B))
theorem Strategy.pair_coordinates {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS') (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v) (b : Fin 2)
    (L : Matrix A I ℂ) (K : Matrix B J ℂ) (D : Matrix A M ℂ) (F : Matrix B N ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = S.projA 0)
    (hk : Kᴴ * K = 1) (hq : K * Kᴴ = S.right 0 0)
    (hd : Dᴴ * D = 1) (hpd : D * Dᴴ = S.projA (lowCoordinate b))
    (hf : Fᴴ * F = 1) (hqf : F * Fᴴ = S.right 0 (lowCoordinate b)) :
    let T := Lᴴ * S.state * K
    let W := Dᴴ * S.state * F
    ∃ (P : Fin 2 → Matrix A (I ⊕ M) ℂ) (Q : Fin 2 → Matrix B (J ⊕ N) ℂ),
      (∀ x, (P x)ᴴ * P x = 1) ∧ (∀ y, (Q y)ᴴ * Q y = 1) ∧
      (∀ x, P x * (P x)ᴴ = S.lowPairA b x) ∧ (∀ y, Q y * (Q y)ᴴ = S.lowPairB b y) ∧
      (∀ x y, (P x)ᴴ * S.state * Q y =
        if x = b ∧ y = 1 then diagonal (signs : I ⊕ M → ℂ) * minusState T W
        else minusState T W) ∧
      (∀ E : Matrix (I ⊕ M) (I ⊕ M) ℂ, E * minusState T W = 0 → E = 0) ∧
      (∀ G : Matrix (J ⊕ N) (J ⊕ N) ℂ, minusState T W * G = 0 → G = 0) := by
  intro T W
  let U := fun x => fromRows (Lᴴ * highRow S.frameA S.highR' S.highS' (aliceLine b x)) Dᴴ
  let V := fun y => fromRows (Kᴴ * highCombo S.frameB u v (highLine y b)) Fᴴ
  have lawU := S.lowA_rows ha L D b hl hp hd hpd
  have lawV := S.lowB_rows ha hb mu mv K F b hk hq hf hqf
  have h0 : L * Lᴴ * S.state = S.state * (K * Kᴴ) := by
    rw [hp,hq]
    exact (S.coordinates 0).1
  have h1 : D * Dᴴ * S.state = S.state * (F * Fᴴ) := by
    rw [hpd,hqf]
    exact (S.coordinates _).1
  have t := corner_faithful S.state L K hl hk h0 S.faithfulLeft S.faithfulRight
  have w := corner_faithful S.state D F hd hf h1 S.faithfulLeft S.faithfulRight
  refine ⟨fun x => (U x)ᴴ, fun y => (V y)ᴴ, ?_, ?_, ?_, ?_, ?_,
    faithful_minus T W t.1 t.2 w.1 w.2⟩
  · intro x
    rw [conjTranspose_conjTranspose]
    exact (lawU x).1
  · intro y
    rw [conjTranspose_conjTranspose]
    exact (lawV y).1
  · intro x
    rw [conjTranspose_conjTranspose]
    exact (lawU x).2
  · intro y
    rw [conjTranspose_conjTranspose]
    exact (lawV y).2
  · intro x y
    rw [conjTranspose_conjTranspose, ← signed_block T W b x y]
    have od (i : Fin 4) : S.frameA i * (D * Dᴴ) = 0 := by
      rw [hpd]
      exact S.left_orthogonal _ _ (high_ne_low i b)
    have ofr (i : Fin 4) : S.frameB i * (F * Fᴴ) = 0 := by
      rw [hqf]
      exact S.right_orthogonal _ _ (high_ne_low i b)
    exact conditional_block S.state L K D F hl hp hd hf ha hb od ofr h1
      (S.frame_match 0) mu mv b x y

end
end LalondeSix
