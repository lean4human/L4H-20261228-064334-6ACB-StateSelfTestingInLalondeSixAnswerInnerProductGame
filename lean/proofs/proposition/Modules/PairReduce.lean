import PairCoordinates
import LowAdapter
open Matrix
open scoped ComplexOrder
namespace LalondeSix
noncomputable section
variable {A B I J M N : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype M] [Fintype N] [DecidableEq A] [DecidableEq B]
  [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]
  (S : Strategy (A := A) (B := B))

theorem Strategy.low_transport {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS') (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v) (b : Fin 2)
    (L : Matrix A I ℂ) (K : Matrix B J ℂ) (D : Matrix A M ℂ) (F : Matrix B N ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = S.projA 0)
    (hk : Kᴴ * K = 1) (hq : K * Kᴴ = S.right 0 0)
    (hd : Dᴴ * D = 1) (hpd : D * Dᴴ = S.projA (lowCoordinate b))
    (hf : Fᴴ * F = 1) (hqf : F * Fᴴ = S.right 0 (lowCoordinate b)) :
    ∃ (E : Matrix I M ℂ) (G : Matrix J N ℂ),
      E * Eᴴ = 1 ∧ Eᴴ * E = 1 ∧ G * Gᴴ = 1 ∧ Gᴴ * G = 1 ∧
      E * (Dᴴ * S.state * F) * (-G)ᴴ = (1/2 : ℂ) • (Lᴴ * S.state * K) := by
  obtain ⟨P,Q,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    S.pair_coordinates ha hb mu mv b L K D F hl hp hk hq hd hpd hf hqf
  exact S.low_branch b _ _ P Q h₁ h₂ h₃ h₄ h₅ h₆ h₇

theorem Strategy.low_rows {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS') (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v) (b : Fin 2)
    (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = S.projA 0)
    (hk : Kᴴ * K = 1) (hq : K * Kᴴ = S.right 0 0) :
    ∃ (U : Matrix I A ℂ) (V : Matrix J B ℂ),
      Uᴴ * U = S.projA (lowCoordinate b) ∧ Vᴴ * V = S.right 0 (lowCoordinate b) ∧
      U * Uᴴ = 1 ∧ V * Vᴴ = 1 ∧ U * S.state * Vᴴ = (1/2 : ℂ) • (Lᴴ * S.state * K) := by
  have h := S.coordinates (lowCoordinate b)
  obtain ⟨m,D,hd,hpd⟩ := projection_basis _ h.2.1 h.2.2.1
  obtain ⟨n,F,hf,hqf⟩ := projection_basis _ (S.right_pos 0 (lowCoordinate b)).isHermitian h.2.2.2
  obtain ⟨E,G,he₁,he₂,hg₁,hg₂,z⟩ :=
    S.low_transport ha hb mu mv b L K D F hl hp hk hq hd hpd hf hqf
  refine ⟨E * Dᴴ, (-G) * Fᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc D, he₂, Matrix.mul_one, hpd]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc F, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg Gᴴ G, neg_neg,
      hg₂, Matrix.mul_one, hqf]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc E, hd, Matrix.mul_one, he₁]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (-G), hf, Matrix.mul_one, conjTranspose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, hg₁]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← z]
    simp only [Matrix.mul_assoc]

end
end LalondeSix
