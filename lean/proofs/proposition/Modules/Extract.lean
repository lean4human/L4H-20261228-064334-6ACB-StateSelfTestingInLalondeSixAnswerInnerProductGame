import Pack

namespace LalondeSix
open Matrix
noncomputable section
variable {m n : ℕ} {R S : Type} [Fintype R] [Fintype S]

theorem extract_of_isometries [Nonempty R] [Nonempty S]
    (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (P : Fin 6 → Matrix R (Fin m) ℂ) (Q : Fin 6 → Matrix S (Fin n) ℂ)
    (T : Matrix R S ℂ) (hp : gram P = 1) (hq : gram Q = 1)
    (hb : ∀ a b, P a * X * (Q b)ᴴ = amp a b • T) : lalExtract X := by
  have h : sqF X = 1 := by rw [sqF_eq, show (∑ i, ∑ j, Complex.normSq (X i j)) = 1 from hu]; simp
  have hT := normalized P Q X T hp hq h hb
  let e := (Fintype.equivFin R).symm
  let f := (Fintype.equivFin S).symm
  refine ⟨Fintype.card R, Fintype.card S, asArray e f (normalizeAux T),
    rows e P, dualRows f Q, Fintype.card_pos, Fintype.card_pos, asArray_unit e f _ hT,
    (rows_gram e P).trans hp, dualRows_iso f Q hq, ?_⟩
  intro a b i j
  rw [block_entry e f P Q X, hb]
  exact amp_entry T a b (e i) (f j)

/-- Extraction from occupied coordinates only. Bob's coordinates act on the right via
the adjoint. No rank equality or coordinate surjectivity is required. -/
theorem extract_of_blocks (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (P : Fin 6 → Matrix R (Fin m) ℂ) (Q : Fin 6 → Matrix S (Fin n) ℂ)
    (T : Matrix R S ℂ)
    (hp : gram P * gram P = gram P) (hq : gram Q * gram Q = gram Q)
    (hl : gram P * X = X) (hr : X * gram Q = X)
    (hb : ∀ a b, P a * X * (Q b)ᴴ = amp a b • T) : lalExtract X := by
  let : Nonempty (R ⊕ Fin m) := ⟨Sum.inr ⟨0,hm⟩⟩
  let : Nonempty (S ⊕ Fin n) := ⟨Sum.inr ⟨0,hn⟩⟩
  apply extract_of_isometries X hu (extendRows P) (extendRows Q) (pad T (Fin m) (Fin n))
    (extended_gram P hp) (extended_gram Q hq)
  intro a b
  rw [extended_block P Q X hl hr, hb, pad_smul]

theorem extract_of_diagonal (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℂ) (hu : lalUnit X)
    (P : Fin 6 → Matrix R (Fin m) ℂ) (Q : Fin 6 → Matrix S (Fin n) ℂ)
    (T : Matrix R S ℂ)
    (hp : gram P * gram P = gram P) (hq : gram Q * gram Q = gram Q)
    (hl : gram P * X = X) (hr : X * gram Q = X)
    (off : ∀ a b, a ≠ b → P a * X * (Q b)ᴴ = 0)
    (lo : ∀ a : Fin 6, a.val < 2 → P a * X * (Q a)ᴴ = (1/2 : ℂ) • T)
    (hi : ∀ a : Fin 6, 2 ≤ a.val → P a * X * (Q a)ᴴ = T) : lalExtract X := by
  apply extract_of_blocks hm hn X hu P Q T hp hq hl hr
  intro a b
  by_cases h : a = b
  · subst b
    rcases lt_or_ge a.val 2 with ha|ha
    · have w : lalWeight a = 1 := by fin_cases a <;> first | rfl | simp at ha
      rw [lo a ha]
      simp [amp, w]
    · have w : lalWeight a = 2 := by fin_cases a <;> first | rfl | simp at ha
      rw [hi a ha]
      norm_num [amp, w]
  · simp [amp, h, off a b h]

end
end LalondeSix
