import HighTransfer
import SixRows
open Matrix
namespace LalondeSix
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (S : Strategy (A := A) (B := B))

theorem Strategy.actual_frames :
    HighFrame S.frameA S.highR' S.highS' ∧ HighFrame S.frameB S.highRB S.highSB := by
  obtain ⟨hr,hs,hu,hv⟩ := S.high_prime_hermitian
  obtain ⟨r0,r1,r2,r3,s0,s2,s1,s3⟩ := S.high_coordinate_swaps
  have ha : HighFrame S.frameA S.highR' S.highS' := by
    apply S.build_frame hr hs _ _ S.high_corner.2.1
    · intro i
      fin_cases i
      · exact r0
      · exact r1
      · exact r2
      · exact r3
    · intro i
      fin_cases i
      · exact s0
      · exact s1
      · exact s2
      · exact s3
    · rw [S.sum_frameA, S.high_reflection_squares.2.1]
    · rw [S.sum_frameA, S.high_reflection_squares.2.2.2]
  exact ⟨ha,S.transfer_frame ha S.match_high_prime.1 S.match_high_prime.2 hu hv⟩

theorem Strategy.game_rows :
    ∃ (m n : ℕ) (U : Fin 6 → Matrix (Fin m) A ℂ) (V : Fin 6 → Matrix (Fin n) B ℂ)
      (T : Matrix (Fin m) (Fin n) ℂ),
      gram U = 1 ∧ gram V = 1 ∧
      (∀ i j, i ≠ j → U i * S.state * (V j)ᴴ = 0) ∧
      (∀ i : Fin 6, i.val < 4 → U i * S.state * (V i)ᴴ = T) ∧
      (∀ i : Fin 6, 4 ≤ i.val → U i * S.state * (V i)ᴴ = (1/2 : ℂ) • T) :=
  S.six_rows S.actual_frames.1 S.actual_frames.2 S.match_high_prime.1 S.match_high_prime.2

theorem Strategy.extract_on_core {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (L : Matrix (Fin m) A ℂ) (K : Matrix (Fin n) B ℂ)
    (hL : Lᴴ * L = 1) (hK : Kᴴ * K = 1) (hx : X = L * S.state * Kᴴ) : lalExtract X := by
  obtain ⟨_,_,P,Q,T,hp,hq,off,hi,lo⟩ := S.game_rows
  exact extract_game_order hm hn X hu L K S.state hL hK hx P Q T hp hq off hi lo

end LalondeSix
