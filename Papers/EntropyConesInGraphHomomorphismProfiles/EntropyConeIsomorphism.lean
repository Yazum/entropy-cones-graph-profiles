import Papers.EntropyConesInGraphHomomorphismProfiles.RelativeEntropyLaws

/-! # Complete local verification of the relative-entropy cone lemma

This is lem:isomorphism of the frozen manuscript, conditional only on the
approved Matúš--Csirmaz tight-part theorem. The rational formulas and their
integer-coordinate inverse are in EntropyLinearCoordinates and
NormalizedEntropyCoordinates; no nonpolyhedrality input is used here.
-/

namespace EntropyConesInGraphHomomorphismProfiles

/-- Closedness, nonnegative orthant inclusion, and the full linear isomorphism
of the two cones, with the empty coordinate retained and fixed to zero. -/
theorem relativeEntropyCone_isomorphism
    (hMC : TightModularInput) (p : ℕ) (hp : 0 < p) :
    IsClosed (relativeEntropyCone (I := Fin p)) ∧
    (∀ x ∈ relativeEntropyCone (I := Fin p), ∀ A, 0 ≤ x A) ∧
    entropyRelativeRealEquiv '' (almostEntropicCone (Fin p) : Set (Finset (Fin p) → ℝ)) =
      relativeEntropyCone (I := Fin p) := by
  exact ⟨relativeEntropyCone_isClosed (hMC p hp),
    fun _ hx A => relativeEntropyCone_nonneg hx A,
    entropyRelative_image_almostEntropic (hMC p hp)⟩

#print axioms relativeEntropyCone_isomorphism

end EntropyConesInGraphHomomorphismProfiles
