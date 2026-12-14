import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyRegrouping

/-! # The one-copy induction for the first Matúš inequality family -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

/-- The difference between the right and left sides of the first Matúš
family, with its exact quadratic coefficients. -/
def matusDefect {I : Type*} [DecidableEq I] (s : ℕ)
    (h : Finset I → ℝ) (A B C D : Finset I) : ℝ :=
  (s : ℝ) * ((s : ℝ) + 3) / 2 * cmi h A B C +
    (s : ℝ) * ((s : ℝ) + 1) / 2 * cmi h A C B +
    cmi h B C A + (s : ℝ) * cmi h A B D +
    (s : ℝ) * mi h C D - (s : ℝ) * mi h A B

/-- The first extension rule specializes to a successor step in the Matúš
family.  Its premise is the preceding inequality on the grouped variables
(AR,BR,CR,D). -/
theorem matusDefect_copy_step (s : ℕ) (h : Finset (Fin 5) → ℝ)
    (hs : Shannon h) (hc : CopyConstraints h)
    (hp : 0 ≤ matusDefect s h {0, 4} {1, 4} {2, 4} {3}) :
    0 ≤ matusDefect (s + 1) h {0} {1} {2} {3} := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := copy_step_inequalities h hs hc
  have q₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr h₁)
  have q₂ := mul_nonneg
    (show 0 ≤ (s : ℝ) * ((s : ℝ) + 3) / 2 by positivity) h₂
  have q₃ := mul_nonneg
    (show 0 ≤ (s : ℝ) * ((s : ℝ) + 1) / 2 by positivity) h₃
  have q₄ := sub_nonneg.mpr h₄
  have q₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) h₅
  unfold matusDefect at hp ⊢
  push_cast
  linear_combination hp + q₁ + q₂ + q₃ + q₄ + q₅

theorem entropyVector_shannon {Ω I : Type*} [Fintype Ω]
    {α : I → Type*} [∀ i, Fintype (α i)]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i) :
    Shannon (entropyVector w X) :=
  entropyVector_conditional_subadditivity hw X

theorem entropic_shannon {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) : Shannon h := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, _, rfl⟩ := hh
  exact entropyVector_shannon hw X

theorem matusDefect_image {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : ℕ) (h : Finset J → ℝ) (f : I → J) (A B C D : Finset I) :
    matusDefect s (fun S => h (S.image f)) A B C D =
      matusDefect s h (A.image f) (B.image f) (C.image f) (D.image f) := by
  simp [matusDefect, cmi, mi, Finset.image_union]

theorem matusDefect_biUnion {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : ℕ) (h : Finset I → ℝ) (S : J → Finset I) (A B C D : Finset J) :
    matusDefect s (fun T => h (T.biUnion S)) A B C D =
      matusDefect s h (A.biUnion S) (B.biUnion S) (C.biUnion S) (D.biUnion S) := by
  simp [matusDefect, cmi, mi, Finset.union_biUnion]

#print axioms matusDefect_copy_step
#print axioms entropic_shannon

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
