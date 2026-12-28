import LowSupports
import LowValue

open Matrix
open scoped ComplexOrder

namespace LalondeSix

variable {A B U V L M : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype L] [Fintype M] [DecidableEq A] [DecidableEq B] [DecidableEq U]
  [DecidableEq V] [DecidableEq L] [DecidableEq M]

omit [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V] [DecidableEq L] [DecidableEq M] in
private theorem compress_losing
    (X : Matrix A B ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (P : Matrix A (U ⊕ L) ℂ) (Q : Matrix B (V ⊕ M) ℂ)
    (hE : E*(P*Pᴴ)=E) (hF : (Q*Qᴴ)*F=F) (hz : E*X*F=0) :
    (Pᴴ*E*P)*(Pᴴ*X*Q)*(Qᴴ*F*Q)=0 := by
  calc
    _ = Pᴴ*((E*(P*Pᴴ))*X*((Q*Qᴴ)*F))*Q := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hE,hF,hz,Matrix.mul_zero,Matrix.zero_mul]

private theorem mismatch_sign (X : Matrix (U ⊕ L) (V ⊕ M) ℂ)
    (E₀ E₁ : Matrix (U ⊕ L) (U ⊕ L) ℂ) (F₀ F₁ : Matrix (V ⊕ M) (V ⊕ M) ℂ)
    (he : E₀+E₁=1) (hf : F₀+F₁=1) (hz₀ : E₀*X*F₀=0) (hz₁ : E₁*X*F₁=0) :
    (E₁-E₀)*X=-(X*(F₁-F₀)) := by
  have hleft : E₀*X=E₀*X*F₁ := by
    calc
      _ = E₀*X*(F₀+F₁) := by rw [hf,Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_add,hz₀,zero_add]
  have hright : X*F₁=E₀*X*F₁ := by
    calc
      _ = (E₀+E₁)*X*F₁ := by rw [he,Matrix.one_mul]
      _ = _ := by rw [Matrix.add_mul,Matrix.add_mul,hz₁,add_zero]
  have hm := hleft.trans hright.symm
  rw [show E₁=1-E₀ by exact eq_sub_of_add_eq' he,
    show F₀=1-F₁ by exact eq_sub_of_add_eq hf,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,hm]
  abel

/-- The four conditional games in one branch identify its low state once the two
parties' occupied pair embeddings and their compressed states have been computed. -/
theorem Strategy.low_branch (S : Strategy (A := A) (B := B)) (branch : Fin 2)
    (T : Matrix U V ℂ) (W : Matrix L M ℂ)
    (P : Fin 2 → Matrix A (U ⊕ L) ℂ) (Q : Fin 2 → Matrix B (V ⊕ M) ℂ)
    (hp : ∀ x, (P x)ᴴ * P x = 1) (hq : ∀ y, (Q y)ᴴ * Q y = 1)
    (hP : ∀ x, P x * (P x)ᴴ = S.lowPairA branch x)
    (hQ : ∀ y, Q y * (Q y)ᴴ = S.lowPairB branch y)
    (hstate : ∀ x y, (P x)ᴴ * S.state * Q y =
      if x = branch ∧ y = 1 then diagonal (signs : U ⊕ L → ℂ) * minusState T W
      else minusState T W)
    (hleft : ∀ E : Matrix (U ⊕ L) (U ⊕ L) ℂ, E * minusState T W = 0 → E = 0)
    (hright : ∀ F : Matrix (V ⊕ M) (V ⊕ M) ℂ, minusState T W * F = 0 → F = 0) :
    ∃ E : Matrix U L ℂ, ∃ F : Matrix V M ℂ,
      E*Eᴴ=1 ∧ Eᴴ*E=1 ∧ F*Fᴴ=1 ∧ Fᴴ*F=1 ∧ E*W*(-F)ᴴ=(1/2:ℂ) • T := by
  let E x a := (P x)ᴴ * S.left (lateAlice x) (paired branch a) * P x
  let F y b := (Q y)ᴴ * S.right (lateBob y) (paired branch b) * Q y
  let X x y := (P x)ᴴ * S.state * Q y
  let Z := minusState T W
  let Z' := diagonal (signs : U ⊕ L → ℂ) * Z
  have he (x : Fin 2) : E x 0 + E x 1 = 1 := by
    unfold E
    rw [← Matrix.add_mul,← Matrix.mul_add,S.lowPairA_sum,← hP x,← Matrix.mul_assoc,hp x,
      Matrix.one_mul,hp x]
  have hf (y : Fin 2) : F y 0 + F y 1 = 1 := by
    unfold F
    rw [← Matrix.add_mul,← Matrix.mul_add,S.lowPairB_sum,← hQ y,← Matrix.mul_assoc,hq y,
      Matrix.one_mul,hq y]
  have hEh (x a : Fin 2) : (E x a).IsHermitian := by
    unfold E
    change ((P x)ᴴ*S.left (lateAlice x) (paired branch a)*P x)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (S.left_pos _ _).isHermitian.eq, Matrix.mul_assoc]
  have hFh (y b : Fin 2) : (F y b).IsHermitian := by
    unfold F
    change ((Q y)ᴴ*S.right (lateBob y) (paired branch b)*Q y)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (S.right_pos _ _).isHermitian.eq, Matrix.mul_assoc]
  have hlose (x y a b : Fin 2) (h : if x=branch ∧ y=1 then a=b else a≠b) :
      E x a * X x y * F y b = 0 := by
    apply compress_losing
    · rw [hP x]
      exact (S.low_effect_support branch x y a b).1
    · rw [hQ y]
      exact (S.low_effect_support branch x y a b).2
    · exact S.losing _ _ _ _ ((table_low branch x y a b).mpr h)
  have hneg (x y : Fin 2) (h : ¬(x=branch ∧ y=1)) :
      E x 0*E x 0=E x 0 ∧ F y 0*F y 0=F y 0 ∧
      (E x 1-E x 0)*Z=Z*(F y 1-F y 0) := by
    have h₀ := hlose x y 0 1 (by rw [ite_eq_right h]; decide)
    have h₁ := hlose x y 1 0 (by rw [ite_eq_right h]; decide)
    have hx : X x y=Z := (hstate x y).trans (ite_eq_right h)
    rw [hx] at h₀ h₁
    exact binary_pair_agreement Z 1 _ _ 1 _ _ (by simp) (by simp) (he x) (hf y)
      (by simp) (by simp) (fun G _ => hleft G) (fun G _ => hright G) h₀ h₁
  let other : Fin 2 := if branch=0 then 1 else 0
  have hother : other ≠ branch := by fin_cases branch <;> decide
  have main := hneg branch 0 (fun h => (by decide : (0 : Fin 2) ≠ 1) h.2)
  have link := hneg other 0 (fun h => hother h.1)
  have next := hneg other 1 (fun h => hother h.1)
  have hflip : (E branch 1-E branch 0)*Z'=-(Z'*(F 1 1-F 1 0)) := by
    have hit : branch=branch ∧ (1 : Fin 2)=1 := ⟨rfl,rfl⟩
    have hx : X branch 1=Z' := (hstate branch 1).trans (ite_eq_left hit)
    have h₀ := hlose branch 1 0 0 (by rw [ite_eq_left hit])
    have h₁ := hlose branch 1 1 1 (by rw [ite_eq_left hit])
    rw [hx] at h₀ h₁
    exact mismatch_sign _ _ _ _ _ (he branch) (hf 1) h₀ h₁
  have hR := reflection_on_corner 1 _ _ (by simp) (he branch) main.1 (by simp) (by simp)
  have hC := reflection_on_corner 1 _ _ (by simp) (hf 0) main.2.1 (by simp) (by simp)
  exact identified_low T W (E branch 1-E branch 0) (E other 1-E other 0)
    (F 0 1-F 0 0) (F 1 1-F 1 0) ((hEh _ _).sub (hEh _ _)) hR
    ((hFh _ _).sub (hFh _ _)) hC hleft hright main.2.2 link.2.2 next.2.2 hflip


end LalondeSix
