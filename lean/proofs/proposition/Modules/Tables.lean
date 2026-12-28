import Mathlib
import Target

namespace LalondeSix

instance (x : Fin 4) (y : Fin 3) (a b : Fin 6) : Decidable (lalLoses x y a b) := by
  unfold lalLoses
  infer_instance

def selected (mask : ℕ) (a : Fin 6) : Bool := mask.testBit a.val

def agreement (x : Fin 4) (y : Fin 3) (left right : ℕ) : Prop :=
  ∀ a b : Fin 6, selected left a ≠ selected right b → lalLoses x y a b

instance (x : Fin 4) (y : Fin 3) (left right : ℕ) : Decidable (agreement x y left right) := by
  unfold agreement
  infer_instance

def agreements : Fin 18 → Fin 4 × Fin 3 × ℕ × ℕ :=
  ![(0, 0, 3, 3), (0, 0, 12, 12), (0, 0, 16, 16), (0, 0, 32, 32),
    (1, 0, 1, 16), (1, 0, 2, 32), (1, 0, 12, 5), (1, 0, 48, 10),
    (2, 0, 3, 6), (2, 0, 12, 17), (2, 0, 48, 40),
    (3, 0, 3, 9), (3, 0, 12, 20), (3, 0, 48, 34),
    (0, 1, 6, 3), (1, 1, 25, 13),
    (0, 2, 37, 49), (1, 2, 40, 3)]

theorem table_agreements (i : Fin 18) :
    agreement (agreements i).1 (agreements i).2.1 (agreements i).2.2.1 (agreements i).2.2.2 := by
  fin_cases i <;> decide

def highRestrictions : Fin 8 → Fin 4 × Fin 3 × Fin 6 × ℕ :=
  ![(2, 1, 0, 14), (2, 1, 1, 49), (2, 2, 0, 13), (2, 2, 1, 50),
    (3, 1, 0, 49), (3, 1, 1, 14), (3, 2, 0, 13), (3, 2, 1, 50)]

theorem table_high (i : Fin 8) (b : Fin 6) :
    selected (highRestrictions i).2.2.2 b = false →
      lalLoses (highRestrictions i).1 (highRestrictions i).2.1 (highRestrictions i).2.2.1 b := by
  fin_cases i <;> fin_cases b <;> decide

def paired (branch sign : Fin 2) : Fin 6 :=
  ⟨2 + 2 * branch.val + sign.val, by
    have hb := branch.isLt
    have hs := sign.isLt
    omega⟩

def lateAlice (x : Fin 2) : Fin 4 := ⟨2 + x.val, by have := x.isLt; omega⟩

def lateBob (y : Fin 2) : Fin 3 := ⟨1 + y.val, by have := y.isLt; omega⟩

theorem table_low (branch x y a b : Fin 2) :
    lalLoses (lateAlice x) (lateBob y) (paired branch a) (paired branch b) ↔
      (if x = branch ∧ y = 1 then a = b else a ≠ b) := by
  fin_cases branch <;> fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> decide


end LalondeSix
