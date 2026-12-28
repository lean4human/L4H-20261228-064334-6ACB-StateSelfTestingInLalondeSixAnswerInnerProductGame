import Mathlib

open Matrix

namespace LalondeSix

def bitOne : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

def bitTwo : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

def signOne : Matrix (Fin 4) (Fin 4) ℚ :=
  diagonal ![1,1,-1,-1]

def signTwo : Matrix (Fin 4) (Fin 4) ℚ :=
  diagonal ![1,-1,1,-1]

def highF : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![(1 / 2 : ℚ) • (1 + signOne * bitOne), (1 / 2 : ℚ) • (1 - bitOne)]

def highG : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![(1 / 2 : ℚ) • (1 + signTwo * bitTwo), (1 / 2 : ℚ) • (1 + bitTwo)]

def highLine : Fin 2 → Fin 2 → Fin 4 → ℚ :=
  ![![![-1/2,1/2,-1/2,-1/2], ![1/2,-1/2,-1/2,-1/2]],
    ![![1/2,1/2,-1/2,-1/2], ![-1/2,1/2,1/2,-1/2]]]

def aliceLine : Fin 2 → Fin 2 → Fin 4 := ![![0,2], ![3,1]]

theorem high_overlap (branch x y : Fin 2) :
    highLine y branch (aliceLine branch x) =
      if x = branch ∧ y = 1 then (1/2 : ℚ) else -1/2 := by
  fin_cases branch <;> fin_cases x <;> fin_cases y <;> norm_num [highLine, aliceLine]

theorem high_pair_projector (y branch : Fin 2) (i j : Fin 4) :
    ((if y = 1 ∧ branch = 1 then highF y else 1 - highF y) *
      (if y = 0 ∧ branch = 0 then highG y else 1 - highG y)) i j =
      highLine y branch i * highLine y branch j := by
  fin_cases y <;> fin_cases branch <;> fin_cases i <;> fin_cases j <;>
    norm_num [highF, highG, highLine, signOne, signTwo, bitOne, bitTwo, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.one_apply]


end LalondeSix
