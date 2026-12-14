import Papers.EntropyConesInGraphHomomorphismProfiles.InformationTransfer
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteTestGraphInputs

/-! # cor:test: no bounded-order test for the actual output graph-pair class -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- Full cor:test. The pair is literally an output of the p=4 algorithm.
All finite test hosts (including the empty host), all actual nonempty finite
tensor families (allowing empty factors), and the empty numerical product are
covered, while another ordinary finite simple host strictly violates the
edge-normalized comparison. -/
theorem no_bounded_order_test (hMC : TightModularInput)
    (hNP : AlmostEntropicFourNonpolyhedral) (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ a : NonemptySubset (Fin 4) → ℚ,
      InformationOutputGuarantees 4 k a ∧
      (∀ (W : Type) [Fintype W] (G : SimpleGraph W), Fintype.card W ≤ N →
        normalizedHomDensity (informationGCode 4 k a).graph G ≤
          normalizedHomDensity (informationFCode 4 k a).graph G) ∧
      (∀ (S : Type) [Fintype S] [Nonempty S] (W : S → Type) [∀ s, Fintype (W s)]
        (G : ∀ s, SimpleGraph (W s)), (∀ s, Fintype.card (W s) ≤ N) →
        normalizedHomDensity (informationGCode 4 k a).graph (tensorFamily G) ≤
          normalizedHomDensity (informationFCode 4 k a).graph (tensorFamily G)) ∧
      (∀ (S : Type) [Fintype S] (W : S → Type) [∀ s, Fintype (W s)]
        (G : ∀ s, SimpleGraph (W s)), (∀ s, Fintype.card (W s) ≤ N) →
        (∏ s, normalizedHomDensity (informationGCode 4 k a).graph (G s)) ≤
          ∏ s, normalizedHomDensity (informationFCode 4 k a).graph (G s)) ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
        normalizedHomDensity (informationFCode 4 k a).graph G <
          normalizedHomDensity (informationGCode 4 k a).graph G := by
  obtain ⟨a, ha, ht⟩ := exists_invalid_information_passing_host_tests hMC hNP k N
  refine ⟨a, information_output_guarantees 4 k (by decide) hk a, ?_, ?_, ?_,
    information_invalid_finite_witness hMC 4 k (by decide) a ha⟩
  · intro W _ G hN
    exact informationCodes_pass_all_bounded_hosts (by decide) a ht G hN
  · intro S _ _ W _ G hN
    exact informationCodes_pass_bounded_tensor_hosts (by decide) a ht G hN
  · intro S _ W _ G hN
    exact informationCodes_pass_bounded_normalized_products (by decide) a ht G hN

end

#print axioms no_bounded_order_test

end EntropyConesInGraphHomomorphismProfiles

