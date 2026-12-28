import Effects

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace LalondeSix

variable {A B α β : Type*} [Fintype A] [Fintype B] [Fintype α] [Fintype β]
  [DecidableEq A] [DecidableEq B] [DecidableEq α] [DecidableEq β]

def coarse {I C : Type*} (E : C → Matrix I I ℂ) (s : Finset C) : Matrix I I ℂ :=
  ∑ a ∈ s, E a

omit [Fintype A] in
theorem coarse_compl (E : α → Matrix A A ℂ) (s : Finset α) (h : (∑ a, E a) = 1) :
    coarse E sᶜ = 1 - coarse E s := by
  have he := Finset.sum_add_sum_compl s E
  change coarse E s + coarse E sᶜ = ∑ a, E a at he
  rw [h] at he
  rw [← he, add_sub_cancel_left]

omit [Fintype α] [Fintype β] [DecidableEq A] [DecidableEq B] [DecidableEq α] [DecidableEq β] in
theorem joint_sum_zero (X : Matrix A B ℂ)
    (E : α → Matrix A A ℂ) (F : β → Matrix B B ℂ)
    (s : Finset α) (t : Finset β)
    (h : ∀ a ∈ s, ∀ b ∈ t, E a * X * F b = 0) :
    coarse E s * X * coarse F t = 0 := by
  unfold coarse
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Matrix.sum_mul, Matrix.sum_mul]
  exact Finset.sum_eq_zero (fun a ha => h a ha b hb)

theorem coarse_agreement (X : Matrix A B ℂ) (E : α → Matrix A A ℂ)
    (F : β → Matrix B B ℂ) (s : Finset α) (t : Finset β)
    (hE : (∑ a, E a) = 1) (hF : (∑ b, F b) = 1)
    (faithfulLeft : ∀ L : Matrix A A ℂ, L * X = 0 → L = 0)
    (faithfulRight : ∀ L : Matrix B B ℂ, X * L = 0 → L = 0)
    (hMismatch : ∀ a b, ¬ (a ∈ s ↔ b ∈ t) → E a * X * F b = 0) :
    coarse E s * coarse E s = coarse E s ∧ coarse F t * coarse F t = coarse F t ∧
    coarse E s * X = X * coarse F t := by
  apply coarse_projectivity X _ _ faithfulLeft faithfulRight
  · rw [← coarse_compl F t hF]
    exact joint_sum_zero X E F s tᶜ fun a ha b hb =>
      hMismatch a b fun h => (Finset.mem_compl.mp hb) (h.mp ha)
  · rw [← coarse_compl E s hE]
    exact joint_sum_zero X E F sᶜ t fun a ha b hb =>
      hMismatch a b fun h => (Finset.mem_compl.mp ha) (h.mpr hb)

omit [Fintype α] [DecidableEq α] in
theorem sandwich_zero (P E : Matrix A A ℂ) (hP : P.IsHermitian) (hE : E.PosSemidef)
    (hz : P * E * P = 0) : E * P = 0 ∧ P * E = 0 := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  change E = Uᴴ * U at hU
  have hu : U * P = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    simpa only [conjTranspose_mul, hP.eq, hU, Matrix.mul_assoc] using hz)
  have hEP : E * P = 0 := by rw [hU, Matrix.mul_assoc, hu, Matrix.mul_zero]
  refine ⟨hEP, ?_⟩
  simpa only [conjTranspose_mul, hP.eq, hE.isHermitian.eq, conjTranspose_zero] using
    congrArg Matrix.conjTranspose hEP

omit [Fintype A] [Fintype α] [DecidableEq A] [DecidableEq α] in
theorem coarse_hermitian {C : Type*} (E : C → Matrix A A ℂ) (s : Finset C)
    (hE : ∀ a, (E a).PosSemidef) : (coarse E s).IsHermitian := by
  change (coarse E s)ᴴ = coarse E s
  simp only [coarse, Matrix.conjTranspose_sum, fun a => (hE a).isHermitian.eq]

omit [Fintype α] [DecidableEq α] in
private theorem individual_zero {C : Type*} (P : Matrix A A ℂ)
    (E : C → Matrix A A ℂ) (s : Finset C) (hP : P.IsHermitian) (hE : ∀ a, (E a).PosSemidef)
    (hz : P * coarse E s * P = 0) {a : C} (ha : a ∈ s) : P * E a = 0 := by
  have hpos (j : C) : 0 ≤ P * E j * P := by
    simpa only [hP.eq] using ((hE j).mul_mul_conjTranspose_same P).nonneg
  have hz' : (∑ j ∈ s, P * E j * P) = 0 := by
    simpa only [coarse, Matrix.mul_sum, Matrix.sum_mul] using hz
  have hj : P * E a * P = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp hz' _ ha
  exact (sandwich_zero P (E a) hP (hE a) hj).2

theorem coarse_action (E : α → Matrix A A ℂ) (s : Finset α)
    (hE : ∀ a, (E a).PosSemidef) (hsum : (∑ a, E a) = 1)
    (hP : coarse E s * coarse E s = coarse E s) (a : α) :
    coarse E s * E a = if a ∈ s then E a else 0 := by
  let P := coarse E s
  have hh : P.IsHermitian := coarse_hermitian E s hE
  have hh' : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hh
  have hp : P * P = P := hP
  change P * E a = if a ∈ s then E a else 0
  by_cases ha : a ∈ s
  · have hz : (1 - P) * coarse E s * (1 - P) = 0 := by
      change (1 - P) * P * (1 - P) = 0
      simp [Matrix.sub_mul, hp]
    have hzero := individual_zero (1 - P) E s hh' hE hz ha
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
    rw [ite_eq_left ha]
    exact hzero.symm
  · have hz : P * coarse E sᶜ * P = 0 := by
      rw [coarse_compl E s hsum]
      change P * (1 - P) * P = 0
      simp [Matrix.mul_sub, hp]
    have hzero := individual_zero P E sᶜ hh hE hz (Finset.mem_compl.mpr ha)
    rw [ite_eq_right ha]
    exact hzero

theorem coarse_intersection (E : α → Matrix A A ℂ) (s t : Finset α)
    (hE : ∀ a, (E a).PosSemidef) (hsum : (∑ a, E a) = 1)
    (hP : coarse E s * coarse E s = coarse E s) :
    coarse E s * coarse E t = coarse E (s ∩ t) := by
  change coarse E s * (∑ a ∈ t, E a) = ∑ a ∈ s ∩ t, E a
  rw [Matrix.mul_sum]
  simp only [coarse_action E s hE hsum hP]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [and_comm]


end LalondeSix
