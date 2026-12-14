import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteAnchorTests
import Papers.EntropyConesInGraphHomomorphismProfiles.InformationValidity

/-! # A genuine information-inequality input invisible to bounded anchor tests -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section
open AnchoredTemplateGluing

variable {V : Type} [Fintype V]

/-- The finite-test obstruction is already an input to the theorem's actual
information-inequality algorithm. It is false for a finite joint law, yet its
relative-entropy transform passes every positive anchor law in every test host. -/
theorem finiteAnchorTests_information_failure
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral)
    (H : SimpleGraph V) (A : Set V) (r : Fin 4 ↪ V) (N : ℕ) :
    ∃ a : NonemptySubset (Fin 4) → ℚ,
      ¬ InformationInequalityValid a ∧
      ∀ (i : FiniteHostTestIndex N) (y : A → Fin (i.1.1 + 1)),
        0 < Nat.card (AnchorHom H A (finiteHostTestGraph i) y) →
        coordinateDot (fun S => (informationToRelativeCoefficients a S : ℝ))
            (anchorKernelQ H A r (finiteHostTestGraph i) y) ≤
          positiveCoefficientMass (fun S => (informationToRelativeCoefficients a S : ℝ)) *
              anchorKernelU H A r (finiteHostTestGraph i) y +
          negativeCoefficientMass (fun S => (informationToRelativeCoefficients a S : ℝ)) *
              anchorKernelV H A r (finiteHostTestGraph i) y := by
  obtain ⟨g, hg, x, hx, hpos⟩ := finiteAnchorTests_rational_failure hMC hNP H A r N
  refine ⟨informationToRelativeCoefficients g, ?_, ?_⟩
  · intro hv
    have hd := (informationInequalityValid_iff_relative (hMC 4 (by decide)) _).mp hv
    rw [informationToRelative_involutive] at hd
    exact (not_le_of_gt hpos) (hd x hx)
  · simpa only [informationToRelative_involutive] using hg

end

#print axioms finiteAnchorTests_information_failure

end EntropyConesInGraphHomomorphismProfiles

