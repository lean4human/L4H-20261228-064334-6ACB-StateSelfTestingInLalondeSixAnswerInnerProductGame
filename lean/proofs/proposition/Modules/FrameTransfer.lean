import HighMatch
open Matrix
namespace LalondeSix
namespace HighFrame
variable {A B : Type*} [Fintype A] [Fintype B]
  {P : Fin 4 → Matrix A A ℂ} {r s : Matrix A A ℂ}
  {Q : Fin 4 → Matrix B B ℂ} {u v : Matrix B B ℂ}

/-- Use faithfulness only on Bob's side. The three types of Hermiticity
hypothesis come directly from the effects, coarse differences, or projections. -/
theorem transfer (h : HighFrame P r s) (X : Matrix A B ℂ)
    (faith : ∀ F : Matrix B B ℂ, X * F = 0 → F = 0)
    (mq : ∀ i, P i * X = X * Q i) (mu : r * X = X * u) (mv : s * X = X * v)
    (hq : ∀ i, (Q i).IsHermitian) (hu : u.IsHermitian) (hv : v.IsHermitian) :
    HighFrame Q u v := by
  have cancel {F G : Matrix B B ℂ} (e : X * F = X * G) : F = G :=
    sub_eq_zero.mp (faith _ (by rw [Matrix.mul_sub, e, sub_self]))
  have pair {J L : Matrix A A ℂ} {K W : Matrix B B ℂ}
      (hJ : J * X = X * K) (hL : L * X = X * W) : X * (K * W) = J * L * X := by
    rw [← Matrix.mul_assoc, ← hJ, Matrix.mul_assoc, ← hL, ← Matrix.mul_assoc]
  have tot : X * (∑ j, Q j) = (∑ j, P j) * X := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (mq i).symm)
  refine ⟨hq, ?_, ?_, hu, hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply cancel
    rw [pair (mq i) (mq i), h.idem, mq]
  · intro i j hij
    apply faith
    rw [pair (mq i) (mq j), h.orth i j hij, Matrix.zero_mul]
  · apply cancel
    rw [pair mu mu, h.rSq, tot]
  · apply cancel
    rw [pair mv mv, h.sSq, tot]
  · apply cancel
    rw [pair mu mv, pair mv mu, h.comm]
  · intro i
    apply cancel
    rw [pair mu (mq i), pair (mq _) mu, h.rShift]
  · intro i
    apply cancel
    rw [pair mv (mq i), pair (mq _) mv, h.sShift]

end HighFrame
end LalondeSix
