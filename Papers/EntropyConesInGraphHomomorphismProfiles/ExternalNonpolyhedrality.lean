import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyInequalities
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalFourAtomLimits
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalPolyhedralPenalty
import Papers.EntropyConesInGraphHomomorphismProfiles.NonpolyhedralInput

/-! # Four-variable almost-entropic nonpolyhedrality, without an external premise

The proof combines the proved Matúš family, its conditional Ingleton consequence,
the finite four-atom law, and a proved polyhedral separation argument.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

open ExternalNonpoly
noncomputable section

theorem almostEntropicFour_not_polyhedral :
    ¬ IsPolyhedralCone (almostEntropicCone (Fin 4) : Set (Finset (Fin 4) → ℝ)) := by
  intro hpoly
  obtain ⟨L, _, hL⟩ := hpoly.exists_nonneg_penalty_two
    (cmiMap {1} {2} {3}) (cmiMap {2} {3} {1}) (ingletonMap {0} {1} {2} {3})
    (fun _ hh => almostEntropic_cmi_nonneg hh {1} {2} {3})
    (fun _ hh => almostEntropic_cmi_nonneg hh {2} {3} {1})
    (fun _ hh h₁ h₂ => almostEntropic_conditional_ingleton hh {0} {1} {2} {3} h₁ h₂)
  obtain ⟨ε, hε, hε', hnegative⟩ := ExternalFourAtom.exists_negative_penalty L L
  have hpositive := hL (ExternalFourAtom.h ε)
    (ExternalFourAtom.h_almostEntropic hε.le hε')
  simp only [cmiMap_apply, ingletonMap_apply] at hpositive
  nlinarith

/-- The precise 15-coordinate proposition formerly supplied as the second
external theorem is now proved within the pinned Lean environment. -/
theorem almostEntropicFourNonpolyhedral : AlmostEntropicFourNonpolyhedral := by
  intro hpoly
  exact almostEntropicFour_not_polyhedral (polyhedral_almostEntropic_iff.mpr hpoly)

#print axioms almostEntropicFour_not_polyhedral
#print axioms almostEntropicFourNonpolyhedral

end
end EntropyConesInGraphHomomorphismProfiles
