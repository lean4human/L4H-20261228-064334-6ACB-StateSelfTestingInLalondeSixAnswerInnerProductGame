import PairReduce
import GameOrder
open Matrix
open scoped ComplexOrder
namespace LalondeSix
noncomputable section
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]
  (S : Strategy (A := A) (B := B))

omit [DecidableEq A] in
private theorem rows_support (U : Matrix I A ℂ) (P : Matrix A A ℂ)
    (hp : Uᴴ * U = P) (hu : U * Uᴴ = 1) : U * P = U := by
  rw [← hp, ← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem Strategy.rows_off (U : Fin 6 → Matrix I A ℂ) (V : Fin 6 → Matrix J B ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = S.projA i) (hV : ∀ i, (V i)ᴴ * V i = S.right 0 i)
    (eU : ∀ i, U i * (U i)ᴴ = 1) (eV : ∀ i, V i * (V i)ᴴ = 1)
    (i j : Fin 6) (hij : i ≠ j) : U i * S.state * (V j)ᴴ = 0 := by
  apply off_of_transport S.state U V S.projA (S.right 0) (fun i => (S.coordinates i).1)
    (fun i => rows_support _ _ (hU i) (eU i)) _ i j hij
  intro a b hn
  have h : S.right 0 b * (V b)ᴴ = (V b)ᴴ := by
    rw [← hV, Matrix.mul_assoc, eV, Matrix.mul_one]
  rw [← h, ← Matrix.mul_assoc, S.right_orthogonal a b hn, Matrix.zero_mul]

theorem Strategy.each_row {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS') (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v)
    (L : Matrix A I ℂ) (K : Matrix B J ℂ)
    (hl : Lᴴ * L = 1) (hp : L * Lᴴ = S.projA 0)
    (hk : Kᴴ * K = 1) (hq : K * Kᴴ = S.right 0 0) (i : Fin 6) :
    ∃ (U : Matrix I A ℂ) (V : Matrix J B ℂ),
      Uᴴ * U = S.projA i ∧ Vᴴ * V = S.right 0 i ∧ U * Uᴴ = 1 ∧ V * Vᴴ = 1 ∧
      U * S.state * Vᴴ =
        if i.val < 4 then Lᴴ * S.state * K else (1/2 : ℂ) • (Lᴴ * S.state * K) := by
  split
  · rename_i hi
    let j : Fin 4 := ⟨i.val,hi⟩
    exact ⟨Lᴴ * highRow S.frameA S.highR' S.highS' j, Kᴴ * highRow S.frameB u v j,
      ha.thin_initial L hp j, hb.thin_initial K hq j, ha.thin_final L hl hp j,
      hb.thin_final K hk hq j, thin_diagonal S.state L K hl hp hb (S.frame_match 0) mu mv j⟩
  · rename_i hi
    have h : i = 4 ∨ i = 5 := by omega
    rcases h with h | h <;> subst i
    · exact S.low_rows ha hb mu mv 0 L K hl hp hk hq
    · exact S.low_rows ha hb mu mv 1 L K hl hp hk hq

theorem Strategy.six_rows {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA S.highR' S.highS') (hb : HighFrame S.frameB u v)
    (mu : S.matching S.highR' u) (mv : S.matching S.highS' v) :
    ∃ (m n : ℕ) (U : Fin 6 → Matrix (Fin m) A ℂ) (V : Fin 6 → Matrix (Fin n) B ℂ)
      (T : Matrix (Fin m) (Fin n) ℂ),
      gram U = 1 ∧ gram V = 1 ∧
      (∀ i j, i ≠ j → U i * S.state * (V j)ᴴ = 0) ∧
      (∀ i : Fin 6, i.val < 4 → U i * S.state * (V i)ᴴ = T) ∧
      (∀ i : Fin 6, 4 ≤ i.val → U i * S.state * (V i)ᴴ = (1/2 : ℂ) • T) := by
  have h := S.coordinates 0
  obtain ⟨m,L,hl,hp⟩ := projection_basis _ h.2.1 h.2.2.1
  obtain ⟨n,K,hk,hq⟩ := projection_basis _ (S.right_pos 0 0).isHermitian h.2.2.2
  choose U V hU hV eU eV d using S.each_row ha hb mu mv L K hl hp hk hq
  refine ⟨m,n,U,V,Lᴴ * S.state * K,?_,?_,S.rows_off U V hU hV eU eV,?_,?_⟩
  · simp only [gram, hU, S.projA_sum]
  · simp only [gram, hV, S.right_sum]
  · exact fun i hi => (d i).trans (ite_eq_left hi)
  · exact fun i hi => (d i).trans (ite_eq_right (Nat.not_lt.mpr hi))

end
end LalondeSix
