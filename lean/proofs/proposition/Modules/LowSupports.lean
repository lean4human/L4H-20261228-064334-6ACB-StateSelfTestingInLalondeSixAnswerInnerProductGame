import HighMasks

open Matrix Finset
open scoped ComplexOrder

namespace LalondeSix

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def highLowA (branch x : Fin 2) : Fin 6 :=
  ![![(0 : Fin 6), 2], ![3, 1]] branch x

def lowCoordinate (branch : Fin 2) : Fin 6 := ![4, 5] branch

private def lowRow (branch x : Fin 2) : Fin 18 := ![![9, 12], ![10, 13]] branch x

def Strategy.lowPairA (S : Strategy (A := A) (B := B)) (branch x : Fin 2) :=
  S.projA (highLowA branch x) + S.projA (lowCoordinate branch)

def Strategy.lowPairB (S : Strategy (A := A) (B := B)) (branch y : Fin 2) :=
  S.rightCoarse (lateBob y) (if branch = 0 then 12 else 48)

private def fRow (y : Fin 2) : Fin 18 := ![14,16] y
private def gRow (y : Fin 2) : Fin 18 := ![15,17] y

def Strategy.lowF (S : Strategy (A := A) (B := B)) (y : Fin 2) :=
  S.rightCoarse (lateBob y) (agreements (fRow y)).2.2.2

def Strategy.lowG (S : Strategy (A := A) (B := B)) (y : Fin 2) :=
  S.rightCoarse (lateBob y) (agreements (gRow y)).2.2.2

theorem Strategy.lowPairA_sum (S : Strategy (A := A) (B := B)) (b x : Fin 2) :
    S.left (lateAlice x) (paired b 0) + S.left (lateAlice x) (paired b 1) = S.lowPairA b x := by
  have h := S.base_row (lowRow b x) (by fin_cases b <;> fin_cases x <;> decide)
  have hx : (agreements (lowRow b x)).1 = lateAlice x := by fin_cases b <;> fin_cases x <;> decide
  have h₁ : labels (agreements (lowRow b x)).2.2.1 = {paired b 0, paired b 1} := by
    fin_cases b <;> fin_cases x <;> decide
  have h₂ : labels (agreements (lowRow b x)).2.2.2 = {highLowA b x, lowCoordinate b} := by
    fin_cases b <;> fin_cases x <;> decide
  have h₃ : paired b 0 ≠ paired b 1 := by fin_cases b <;> decide
  have h₄ : highLowA b x ≠ lowCoordinate b := by fin_cases b <;> fin_cases x <;> decide
  rw [Strategy.leftCoarse, coarse, coarse, hx, h₁, h₂, Finset.sum_pair h₃, Finset.sum_pair h₄] at h
  exact h

theorem Strategy.lowPairA_idem (S : Strategy (A := A) (B := B)) (b x : Fin 2) :
    S.lowPairA b x * S.lowPairA b x = S.lowPairA b x := by
  have h₁ : highLowA b x ≠ lowCoordinate b := by fin_cases b <;> fin_cases x <;> decide
  unfold Strategy.lowPairA
  simp [Matrix.add_mul, Matrix.mul_add, S.coord_mul, h₁, Ne.symm h₁]

theorem Strategy.lowPairB_sum (S : Strategy (A := A) (B := B)) (b y : Fin 2) :
    S.right (lateBob y) (paired b 0) + S.right (lateBob y) (paired b 1) = S.lowPairB b y := by
  have h : labels (if b = 0 then 12 else 48) = {paired b 0, paired b 1} := by
    fin_cases b <;> decide
  have hn : paired b 0 ≠ paired b 1 := by fin_cases b <;> decide
  unfold Strategy.lowPairB Strategy.rightCoarse coarse
  rw [h, Finset.sum_pair hn]

private theorem idem_complement {R : Type*} [Ring R] (P : R) (hp : P*P=P) :
    (1-P)*(1-P)=1-P := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]

theorem Strategy.lowPairB_formula (S : Strategy (A := A) (B := B)) (b y : Fin 2) :
    S.lowPairB b y =
      (if y=1 ∧ b=1 then S.lowF y else 1-S.lowF y) *
      (if y=0 ∧ b=0 then S.lowG y else 1-S.lowG y) ∧
    S.lowPairB b y * S.lowPairB b y = S.lowPairB b y := by
  let E := S.right (lateBob y)
  let p := labels (agreements (fRow y)).2.2.2
  let q := labels (agreements (gRow y)).2.2.2
  let p' := if y=1 ∧ b=1 then p else pᶜ
  let q' := if y=0 ∧ b=0 then q else qᶜ
  have hf : coarse E p * coarse E p = coarse E p := by
    have h := (S.table_match (fRow y)).2.1
    have hy : (agreements (fRow y)).2.1 = lateBob y := by fin_cases y <;> decide
    rw [Strategy.rightCoarse,hy] at h
    exact h
  have hg : coarse E q * coarse E q = coarse E q := by
    have h := (S.table_match (gRow y)).2.1
    have hy : (agreements (gRow y)).2.1 = lateBob y := by fin_cases y <;> decide
    rw [Strategy.rightCoarse,hy] at h
    exact h
  have hpf : coarse E p' = (if y=1 ∧ b=1 then S.lowF y else 1-S.lowF y) := by
    unfold p' Strategy.lowF Strategy.rightCoarse
    split_ifs
    · rfl
    · exact coarse_compl _ _ (S.right_sum _)
  have hqg : coarse E q' = (if y=0 ∧ b=0 then S.lowG y else 1-S.lowG y) := by
    unfold q' Strategy.lowG Strategy.rightCoarse
    split_ifs
    · rfl
    · exact coarse_compl _ _ (S.right_sum _)
  have hp : coarse E p' * coarse E p' = coarse E p' := by
    unfold p'
    split_ifs
    · exact hf
    · rw [coarse_compl _ _ (S.right_sum _)]
      exact idem_complement _ hf
  have hq : coarse E q' * coarse E q' = coarse E q' := by
    unfold q'
    split_ifs
    · exact hg
    · rw [coarse_compl _ _ (S.right_sum _)]
      exact idem_complement _ hg
  have hint : p' ∩ q' = labels (if b=0 then 12 else 48) := by
    fin_cases b <;> fin_cases y <;> decide
  have hprod : coarse E p' * coarse E q' = S.lowPairB b y := by
    rw [coarse_intersection _ _ _ (S.right_pos _) (S.right_sum _) hp,hint]
    rfl
  have hc : coarse E q' * coarse E p' = coarse E p' * coarse E q' := by
    rw [coarse_intersection _ _ _ (S.right_pos _) (S.right_sum _) hp,
      coarse_intersection _ _ _ (S.right_pos _) (S.right_sum _) hq, Finset.inter_comm]
  refine ⟨by rw [← hpf,← hqg,hprod], ?_⟩
  rw [← hprod]
  calc
    _ = coarse E p' * ((coarse E q' * coarse E p') * coarse E q') := by
      simp only [Matrix.mul_assoc]
    _ = (coarse E p' * coarse E p') * (coarse E q' * coarse E q') := by
      rw [hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp,hq]

theorem Strategy.low_effect_support (S : Strategy (A := A) (B := B)) (b x y a c : Fin 2) :
    S.left (lateAlice x) (paired b a)*S.lowPairA b x=S.left (lateAlice x) (paired b a) ∧
    S.lowPairB b y*S.right (lateBob y) (paired b c)=S.right (lateBob y) (paired b c) := by
  let ax := S.left (lateAlice x)
  let by' := S.right (lateBob y)
  have hn : paired b 0 ≠ paired b 1 := by fin_cases b <;> decide
  have hl : coarse ax {paired b 0, paired b 1}=S.lowPairA b x := by
    rw [coarse, Finset.sum_pair hn]
    exact S.lowPairA_sum b x
  have hr : coarse by' {paired b 0, paired b 1}=S.lowPairB b y := by
    rw [coarse, Finset.sum_pair hn]
    exact S.lowPairB_sum b y
  have hm (k : Fin 2) : paired b k ∈ ({paired b 0,paired b 1} : Finset (Fin 6)) := by
    fin_cases k
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hA := coarse_action ax {paired b 0,paired b 1} (S.left_pos _) (S.left_sum _)
    (by rw [hl]; exact S.lowPairA_idem b x) (paired b a)
  have hB := coarse_action by' {paired b 0,paired b 1} (S.right_pos _) (S.right_sum _)
    (by rw [hr]; exact (S.lowPairB_formula b y).2) (paired b c)
  rw [ite_eq_left (hm a)] at hA
  rw [ite_eq_left (hm c), hr] at hB
  have hherm := coarse_hermitian ax {paired b 0,paired b 1} (S.left_pos (lateAlice x))
  have hEl : (ax (paired b a)).IsHermitian := (S.left_pos _ _).isHermitian
  have ha : ax (paired b a)*coarse ax {paired b 0, paired b 1}=ax (paired b a) := by
    simpa only [Matrix.conjTranspose_mul, hherm.eq, hEl.eq] using congrArg Matrix.conjTranspose hA
  rw [hl] at ha
  exact ⟨ha,hB⟩


end LalondeSix
