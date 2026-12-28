import HighPairs

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def row : Fin 4 → Fin 18 := ![0, 1, 6, 7]
private def selectedHigh : Fin 4 → Fin 6 := ![1, 2, 3, 4]
private def other : Fin 4 → Fin 6 := ![0, 3, 2, 5]

def highEnds : Fin 4 → Fin 6 × Fin 6 := ![(0,1), (2,3), (0,2), (1,3)]

def Strategy.highPair (S : Strategy (A := A) (B := B)) (i : Fin 4) :=
  S.projA (highEnds i).1 + S.projA (highEnds i).2

def Strategy.highDiff (S : Strategy (A := A) (B := B)) (i : Fin 4) :=
  S.left (agreements (row i)).1 (selectedHigh i) - S.left (agreements (row i)).1 (other i)

theorem Strategy.highPair_sum (S : Strategy (A := A) (B := B)) (i : Fin 4) :
    S.left (agreements (row i)).1 (selectedHigh i) + S.left (agreements (row i)).1 (other i) =
      S.highPair i := by
  have hl : labels (agreements (row i)).2.2.1 = {selectedHigh i, other i} := by
    fin_cases i <;> decide
  have hr : labels (agreements (row i)).2.2.2 = {(highEnds i).1, (highEnds i).2} := by
    fin_cases i <;> decide
  have hld : selectedHigh i ≠ other i := by fin_cases i <;> decide
  have hrd : (highEnds i).1 ≠ (highEnds i).2 := by fin_cases i <;> decide
  have h := S.base_row (row i) (by fin_cases i <;> decide)
  unfold Strategy.leftCoarse coarse at h
  rw [hl, hr, Finset.sum_pair hld, Finset.sum_pair hrd] at h
  exact h

theorem Strategy.highDiff_properties (S : Strategy (A := A) (B := B)) (i : Fin 4) :
    (S.highDiff i).IsHermitian ∧ (∃ R, S.matching (S.highDiff i) R) ∧
    S.highDiff i * S.highDiff i = S.highPair i ∧
    S.highPair i * S.highDiff i = S.highDiff i ∧
    S.highDiff i * S.highPair i = S.highDiff i := by
  let x := (agreements (row i)).1
  let e := S.left x (selectedHigh i)
  let f := S.left x (other i)
  obtain ⟨R,T,hR,hT,he,hf⟩ := S.high_effects i
  change S.matching e R at hR
  change S.matching f T at hT
  change e * e = e at he
  change f * f = f at hf
  have hh₁ : eᴴ = e := (S.left_pos x (selectedHigh i)).isHermitian.eq
  have hh₂ : fᴴ = f := (S.left_pos x (other i)).isHermitian.eq
  have hed : selectedHigh i ≠ other i := by fin_cases i <;> decide
  have h₁ : e * f = 0 := by
    have h := coarse_action (S.left x) {selectedHigh i} (S.left_pos x) (S.left_sum x)
      (by simpa [coarse, e] using he) (other i)
    simpa [coarse, e, f, Ne.symm hed] using h
  have h₂ : f * e = 0 := by
    simpa only [conjTranspose_mul, hh₁, hh₂, conjTranspose_zero] using
      congrArg Matrix.conjTranspose h₁
  change (e-f).IsHermitian ∧ (∃ U, S.matching (e-f) U) ∧
    (e-f)*(e-f)=S.highPair i ∧ S.highPair i*(e-f)=e-f ∧ (e-f)*S.highPair i=e-f
  have hsum : e + f = S.highPair i := S.highPair_sum i
  rw [← hsum]
  refine ⟨?_, ⟨R-T, ?_⟩, ?_, ?_, ?_⟩
  · change (e-f)ᴴ=e-f
    rw [conjTranspose_sub, hh₁, hh₂]
  · unfold Strategy.matching at *
    rw [Matrix.sub_mul, Matrix.mul_sub, hR, hT]
  all_goals
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      he, hf, h₁, h₂, sub_zero, zero_sub, sub_neg_eq_add, zero_add, add_zero]
  exact (sub_eq_add_neg e f).symm

def Strategy.highSpace (S : Strategy (A := A) (B := B)) :=
  S.projA 0 + S.projA 1 + (S.projA 2 + S.projA 3)

theorem Strategy.coord_mul (S : Strategy (A := A) (B := B)) (i j : Fin 6) :
    S.projA i * S.projA j = if i=j then S.projA i else 0 := by
  split_ifs with h
  · subst j
    exact (S.coordinates i).2.2.1
  · exact S.left_orthogonal i j h

theorem Strategy.highSpace_eq (S : Strategy (A := A) (B := B)) :
    S.highSpace = 1 - S.projA 4 - S.projA 5 := by
  have h := S.projA_sum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change S.projA 0 + (S.projA 1 + (S.projA 2 + (S.projA 3 +
    (S.projA 4 + S.projA 5)))) = 1 at h
  rw [← h]
  unfold Strategy.highSpace
  abel

theorem Strategy.highPair_coord (S : Strategy (A := A) (B := B)) (i : Fin 4) (j : Fin 6) :
    S.highPair i * S.projA j = (if (highEnds i).1=j then S.projA j else 0) +
      (if (highEnds i).2=j then S.projA j else 0) ∧
    S.projA j * S.highPair i = S.highPair i * S.projA j := by
  unfold Strategy.highPair
  constructor
  · rw [Matrix.add_mul, S.coord_mul, S.coord_mul]
    split_ifs with h₁ h₂ <;> simp_all
  · rw [Matrix.mul_add, Matrix.add_mul]
    congr 1 <;> rw [S.coord_mul, S.coord_mul] <;> split_ifs <;> simp_all

theorem Strategy.highPair_space (S : Strategy (A := A) (B := B)) (i : Fin 4) :
    S.highSpace * S.highPair i = S.highPair i ∧ S.highPair i * S.highSpace = S.highPair i := by
  have hz (j : Fin 6) (hj : j = 4 ∨ j = 5) : S.highPair i * S.projA j = 0 := by
    rw [(S.highPair_coord i j).1]
    rcases hj with rfl | rfl <;> fin_cases i <;> change 0+0=0 <;> simp
  have hl (j : Fin 6) (hj : j = 4 ∨ j = 5) : S.projA j * S.highPair i = 0 :=
    (S.highPair_coord i j).2.trans (hz j hj)
  rw [S.highSpace_eq]
  simp [Matrix.sub_mul, Matrix.mul_sub, hl 4 (Or.inl rfl), hl 5 (Or.inr rfl),
    hz 4 (Or.inl rfl), hz 5 (Or.inr rfl)]

theorem Strategy.highDiff_space (S : Strategy (A := A) (B := B)) (i : Fin 4) :
    S.highSpace * S.highDiff i = S.highDiff i ∧ S.highDiff i * S.highSpace = S.highDiff i := by
  have h := (S.highDiff_properties i).2.2.2
  constructor
  · calc
      _ = S.highSpace * (S.highPair i * S.highDiff i) := by rw [h.1]
      _ = _ := by rw [← Matrix.mul_assoc, (S.highPair_space i).1, h.1]
  · calc
      _ = (S.highDiff i * S.highPair i) * S.highSpace := by rw [h.2]
      _ = _ := by rw [Matrix.mul_assoc, (S.highPair_space i).2, h.2]

theorem Strategy.highEntry_space (S : Strategy (A := A) (B := B)) (i : Fin 4) (pick : Bool) :
    let E := S.left (agreements (row i)).1 (if pick then selectedHigh i else other i)
    S.highSpace * E = E ∧ E * S.highSpace = E := by
  let x := (agreements (row i)).1
  let a := if pick then selectedHigh i else other i
  let E := S.left x a
  have hset : labels (agreements (row i)).2.2.1 = {selectedHigh i, other i} := by
    fin_cases i <;> decide
  have hne : selectedHigh i ≠ other i := by fin_cases i <;> decide
  have ha : a ∈ labels (agreements (row i)).2.2.1 := by
    rw [hset]
    cases pick <;> simp [a]
  have hp : S.leftCoarse x (agreements (row i)).2.2.1 = S.highPair i := by
    unfold Strategy.leftCoarse coarse
    rw [hset, Finset.sum_pair hne]
    exact S.highPair_sum i
  have hpair := coarse_action (S.left x) (labels (agreements (row i)).2.2.1)
    (S.left_pos x) (S.left_sum x) (S.table_match (row i)).1 a
  rw [ite_eq_left ha] at hpair
  change S.leftCoarse x (agreements (row i)).2.2.1 * E = E at hpair
  rw [hp] at hpair
  have h : S.highSpace * E = E := by
    calc
      _ = S.highSpace * (S.highPair i * E) := by rw [hpair]
      _ = _ := by rw [← Matrix.mul_assoc, (S.highPair_space i).1, hpair]
  refine ⟨h, ?_⟩
  have hH : S.highSpace.IsHermitian := by
    unfold Strategy.highSpace
    exact ((S.coordinates 0).2.1.add (S.coordinates 1).2.1).add
      ((S.coordinates 2).2.1.add (S.coordinates 3).2.1)
  change E * S.highSpace = E
  have hE : E.IsHermitian := (S.left_pos x a).isHermitian
  simpa only [Matrix.conjTranspose_mul, hH.eq, hE.eq] using
    congrArg Matrix.conjTranspose h

private def oppositePairs (i j : Fin 4) : Prop :=
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)

private instance (i j : Fin 4) : Decidable (oppositePairs i j) := by
  unfold oppositePairs
  infer_instance

theorem Strategy.highPair_disjoint (S : Strategy (A := A) (B := B)) (i j : Fin 4)
    (h : oppositePairs i j) : S.highPair i * S.highPair j = 0 := by
  change S.highPair i * (S.projA (highEnds j).1 + S.projA (highEnds j).2) = 0
  rw [Matrix.mul_add, (S.highPair_coord i _).1, (S.highPair_coord i _).1]
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    change (0+0)+(0+0)=0 <;> simp

theorem Strategy.highPair_diff_disjoint (S : Strategy (A := A) (B := B)) (i j : Fin 4)
    (h : oppositePairs i j) : S.highPair i * S.highDiff j = 0 := by
  calc
    _ = S.highPair i * (S.highPair j * S.highDiff j) := by
      rw [(S.highDiff_properties j).2.2.2.1]
    _ = _ := by rw [← Matrix.mul_assoc, S.highPair_disjoint i j h, Matrix.zero_mul]

theorem Strategy.highDiff_disjoint (S : Strategy (A := A) (B := B)) (i j : Fin 4)
    (h : oppositePairs i j) :
    S.highDiff i * S.highDiff j = 0 := by
  have hi := (S.highDiff_properties i).2.2.2.2
  calc
    _ = (S.highDiff i * S.highPair i) * S.highDiff j := by rw [hi]
    _ = _ := by rw [Matrix.mul_assoc, S.highPair_diff_disjoint i j h, Matrix.mul_zero]


end LalondeSix
