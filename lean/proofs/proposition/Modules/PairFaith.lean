import CornerFaith
import LowValue
open Matrix
namespace LalondeSix
variable {A B L M : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype M]

omit [Fintype B] [Fintype L] in
theorem rect_cancel_left (T : Matrix A B ℂ)
    (h : ∀ E : Matrix A A ℂ, E * T = 0 → E = 0)
    (U : Matrix L A ℂ) (hu : U * T = 0) : U = 0 := by
  ext i j
  let E : Matrix A A ℂ := Matrix.of (fun _ k => U i k)
  have he := h E (by
    ext a b
    exact Matrix.ext_iff.mpr hu i b)
  exact Matrix.ext_iff.mpr he j j

omit [Fintype A] [Fintype M] in
theorem rect_cancel_right (T : Matrix A B ℂ)
    (h : ∀ F : Matrix B B ℂ, T * F = 0 → F = 0)
    (V : Matrix B M ℂ) (hv : T * V = 0) : V = 0 := by
  ext i j
  let F : Matrix B B ℂ := Matrix.of (fun k _ => V k j)
  have hf := h F (by
    ext a b
    exact Matrix.ext_iff.mpr hv a j)
  exact Matrix.ext_iff.mpr hf i i

theorem faithful_minus (T : Matrix A B ℂ) (W : Matrix L M ℂ)
    (ta : ∀ E : Matrix A A ℂ, E * T = 0 → E = 0)
    (tb : ∀ F : Matrix B B ℂ, T * F = 0 → F = 0)
    (wl : ∀ E : Matrix L L ℂ, E * W = 0 → E = 0)
    (wm : ∀ F : Matrix M M ℂ, W * F = 0 → F = 0) :
    (∀ E : Matrix (A ⊕ L) (A ⊕ L) ℂ, E * minusState T W = 0 → E = 0) ∧
    (∀ F : Matrix (B ⊕ M) (B ⊕ M) ℂ, minusState T W * F = 0 → F = 0) := by
  have hc : (-1/2 : ℂ) ≠ 0 := by norm_num
  constructor
  · intro E he
    have left : E.submatrix id Sum.inl * T = 0 := by
      apply (smul_eq_zero.mp (show (-1/2 : ℂ) • (E.submatrix id Sum.inl * T) = 0 from ?_)).resolve_left hc
      ext i j
      have h := Matrix.ext_iff.mpr he i (Sum.inl j)
      simpa [minusState, Matrix.mul_apply, Fintype.sum_sum_type, Finset.mul_sum,
        mul_left_comm] using h
    have right : E.submatrix id Sum.inr * W = 0 := by
      ext i j
      have h := Matrix.ext_iff.mpr he i (Sum.inr j)
      simpa [minusState, Matrix.mul_apply, Fintype.sum_sum_type] using h
    ext i j
    cases j with
    | inl j => exact Matrix.ext_iff.mpr (rect_cancel_left T ta _ left) i j
    | inr j => exact Matrix.ext_iff.mpr (rect_cancel_left W wl _ right) i j
  · intro F hf
    have top : T * F.submatrix Sum.inl id = 0 := by
      apply (smul_eq_zero.mp (show (-1/2 : ℂ) • (T * F.submatrix Sum.inl id) = 0 from ?_)).resolve_left hc
      ext i j
      have h := Matrix.ext_iff.mpr hf (Sum.inl i) j
      simpa [minusState, Matrix.mul_apply, Fintype.sum_sum_type, Finset.mul_sum,
        mul_assoc] using h
    have bot : W * F.submatrix Sum.inr id = 0 := by
      ext i j
      have h := Matrix.ext_iff.mpr hf (Sum.inr i) j
      simpa [minusState, Matrix.mul_apply, Fintype.sum_sum_type] using h
    ext i j
    cases i with
    | inl i => exact Matrix.ext_iff.mpr (rect_cancel_right T tb _ top) i j
    | inr i => exact Matrix.ext_iff.mpr (rect_cancel_right W wm _ bot) i j

end LalondeSix
