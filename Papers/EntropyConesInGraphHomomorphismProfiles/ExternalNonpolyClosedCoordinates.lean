import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyRegrouping
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure

/-! # Continuous information coordinates on the almost-entropic cone -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

variable {I : Type*} [DecidableEq I]

def cmiMap (A B C : Finset I) : (Finset I → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset I => ℝ) (A ∪ C) +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset I => ℝ) (B ∪ C) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset I => ℝ) C -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset I => ℝ) (A ∪ B ∪ C)

@[simp] theorem cmiMap_apply (A B C : Finset I) (h : Finset I → ℝ) :
    cmiMap A B C h = cmi h A B C := rfl

def ingletonMap (A B C D : Finset I) : (Finset I → ℝ) →L[ℝ] ℝ :=
  cmiMap C D A + cmiMap C D B + cmiMap A B ∅ - cmiMap C D ∅

@[simp] theorem ingletonMap_apply (A B C D : Finset I) (h : Finset I → ℝ) :
    ingletonMap A B C D h = ingleton h A B C D := rfl

/-- Every continuous inequality valid on exact entropy vectors extends to
their already-proved closure. -/
theorem nonneg_on_almostEntropic {I : Type}
    {F : (Finset I → ℝ) → ℝ} (hF : Continuous F)
    (hvalid : ∀ h ∈ EntropicVectors I, 0 ≤ F h)
    {h : Finset I → ℝ} (hh : h ∈ almostEntropicCone I) : 0 ≤ F h := by
  apply closure_minimal hvalid (isClosed_le continuous_const hF)
  change h ∈ (almostEntropicCone I : Set (Finset I → ℝ)) at hh
  rwa [almostEntropicCone_eq_closure] at hh

theorem almostEntropic_shannon {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) : Shannon h := by
  intro A B C
  apply nonneg_on_almostEntropic (cmiMap A B C).continuous ?_ hh
  intro g hg
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, _, rfl⟩ := hg
  exact entropyVector_conditional_subadditivity hw X A B C

#print axioms almostEntropic_shannon

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
