import Papers.EntropyConesInGraphHomomorphismProfiles.InformationGraphOutputs
import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledGraphForward
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteInformationTests
import Papers.EntropyConesInGraphHomomorphismProfiles.UniversalComparisons

/-! # Bounded-host tests on the actual executable graph-pair outputs -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

set_option maxHeartbeats 200000
open AnchoredTemplateGluing

theorem informationCodes_le_of_anchor_bounds {p k : ℕ}
    (a : NonemptySubset (Fin p) → ℚ) {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W)
    (hb : ∀ y : Set.range (ProfileTemplates.transferAnchors p k) → W,
      0 < Nat.card (AnchorHom (ProfileTemplates.transferGraph p k)
        (Set.range (ProfileTemplates.transferAnchors p k)) G y) →
      coordinateDot (fun S => (informationToRelativeCoefficients a S : ℝ))
        (anchorKernelQ (ProfileTemplates.transferGraph p k)
          (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k) G y) ≤
      positiveCoefficientMass (fun S => (informationToRelativeCoefficients a S : ℝ)) *
        anchorKernelU (ProfileTemplates.transferGraph p k)
          (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k) G y +
      negativeCoefficientMass (fun S => (informationToRelativeCoefficients a S : ℝ)) *
        anchorKernelV (ProfileTemplates.transferGraph p k)
          (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k) G y) :
    homDensity (informationGCode p k a).graph G ≤ homDensity (informationFCode p k a).graph G := by
  rw [homDensity_source_iso _ _ _ (informationGCodeIso p k a),
    homDensity_source_iso _ _ _ (informationFCodeIso p k a)]
  exact compiledGraph_le_of_anchorKernel_bounds _ _ _ _ G
    (ProfileTemplates.transfer_roots_anchors_disjoint p k) hb

/-- One false finite-law inequality supplies actual output graphs that pass
all graph tests of bounded order. Strict failure elsewhere is added using the
separately proved reverse realization. -/
theorem exists_invalid_information_passing_host_tests
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral) (k N : ℕ) :
    ∃ a : NonemptySubset (Fin 4) → ℚ,
      ¬ InformationInequalityValid a ∧
      ∀ i : FiniteHostTestIndex N,
        homDensity (informationGCode 4 k a).graph (finiteHostTestGraph i) ≤
          homDensity (informationFCode 4 k a).graph (finiteHostTestGraph i) := by
  obtain ⟨a, ha, ht⟩ := finiteAnchorTests_information_failure hMC hNP
    (ProfileTemplates.transferGraph 4 k) (Set.range (ProfileTemplates.transferAnchors 4 k))
    (ProfileTemplates.transferRoots 4 k) N
  refine ⟨a, ha, fun i => ?_⟩
  exact informationCodes_le_of_anchor_bounds a (finiteHostTestGraph i) (ht i)

theorem informationCodes_pass_all_bounded_hosts {p k N : ℕ} (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ)
    (ht : ∀ i : FiniteHostTestIndex N,
      homDensity (informationGCode p k a).graph (finiteHostTestGraph i) ≤
        homDensity (informationFCode p k a).graph (finiteHostTestGraph i))
    {W : Type} [Fintype W] (G : SimpleGraph W) (hN : Fintype.card W ≤ N) :
    normalizedHomDensity (informationGCode p k a).graph G ≤
      normalizedHomDensity (informationFCode p k a).graph G := by
  have he := informationGraphCodes_edges p k hp a
  exact @finiteHostTests_normalized_comparison
    (Fin (informationGCode p k a).order) (Fin (informationFCode p k a).order)
    inferInstance inferInstance (informationGCode_nonempty p k a) (informationFCode_nonempty p k a)
    N (informationGCode p k a).graph (informationFCode p k a).graph
    (lt_of_lt_of_eq he.2 he.1) he.1.symm ht W inferInstance G hN

theorem informationCodes_pass_bounded_tensor_hosts {p k N : ℕ} (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ)
    (ht : ∀ i : FiniteHostTestIndex N,
      homDensity (informationGCode p k a).graph (finiteHostTestGraph i) ≤
        homDensity (informationFCode p k a).graph (finiteHostTestGraph i))
    {S : Type} [Fintype S] [Nonempty S] {W : S → Type} [∀ s, Fintype (W s)]
    (G : ∀ s, SimpleGraph (W s)) (hN : ∀ s, Fintype.card (W s) ≤ N) :
    normalizedHomDensity (informationGCode p k a).graph (tensorFamily G) ≤
      normalizedHomDensity (informationFCode p k a).graph (tensorFamily G) := by
  have he := informationGraphCodes_edges p k hp a
  exact @finiteHostTests_normalized_tensor_comparison_all
    (Fin (informationGCode p k a).order) (Fin (informationFCode p k a).order)
    inferInstance inferInstance (informationGCode_nonempty p k a) (informationFCode_nonempty p k a)
    N (informationGCode p k a).graph (informationFCode p k a).graph
    (lt_of_lt_of_eq he.2 he.1) he.1.symm ht S inferInstance inferInstance W inferInstance G hN


/-- Numerical normalized products include the empty product, on both sides 1. -/
theorem informationCodes_pass_bounded_normalized_products {p k N : ℕ} (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ)
    (ht : ∀ i : FiniteHostTestIndex N,
      homDensity (informationGCode p k a).graph (finiteHostTestGraph i) ≤
        homDensity (informationFCode p k a).graph (finiteHostTestGraph i))
    {S : Type} [Fintype S] {W : S → Type} [∀ s, Fintype (W s)]
    (G : ∀ s, SimpleGraph (W s)) (hN : ∀ s, Fintype.card (W s) ≤ N) :
    (∏ s, normalizedHomDensity (informationGCode p k a).graph (G s)) ≤
      ∏ s, normalizedHomDensity (informationFCode p k a).graph (G s) := by
  apply Finset.prod_le_prod
    (fun s _ => Real.rpow_nonneg (homDensity_nonneg (informationGCode p k a).graph (G s)) _)
  intro s _
  exact informationCodes_pass_all_bounded_hosts hp a ht (G s) (hN s)

end

#print axioms exists_invalid_information_passing_host_tests
#print axioms informationCodes_pass_all_bounded_hosts
#print axioms informationCodes_pass_bounded_tensor_hosts

end EntropyConesInGraphHomomorphismProfiles




