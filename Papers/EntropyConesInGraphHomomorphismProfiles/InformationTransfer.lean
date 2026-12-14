import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledGraphTransfer
import Papers.EntropyConesInGraphHomomorphismProfiles.InformationGraphGuarantees
import Papers.EntropyConesInGraphHomomorphismProfiles.UniversalComparisons

/-! # thm:transfer: the complete effective information-inequality reduction -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

set_option maxHeartbeats 800000

/-- An invalid finite-law input has a strict counterexample among ordinary
nonempty finite simple hosts for the actual executable output codes. -/
theorem information_invalid_finite_witness (hMC : TightModularInput)
    (p k : ℕ) (hp : 0 < p) (a : NonemptySubset (Fin p) → ℚ)
    (ha : ¬ InformationInequalityValid a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      normalizedHomDensity (informationFCode p k a).graph G <
        normalizedHomDensity (informationGCode p k a).graph G := by
  have hg : ¬ ValidRelativeInequality (fun S => (informationToRelativeCoefficients a S : ℝ)) :=
    fun h => ha ((informationInequalityValid_iff_relative (hMC p hp) a).mpr h)
  obtain ⟨n, G, hG⟩ := compiledGraph_strict_finite_witness_of_invalid
    (ProfileTemplates.transferGraph p k) (ProfileTemplates.transferGraph_rigid p k)
    (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
    (ProfileTemplates.transferRow p k)
    (fun hz => ProfileTemplates.transferRow_not_roots_or_anchors p k (Or.inl hz))
    (fun hz => ProfileTemplates.transferRow_not_roots_or_anchors p k (Or.inr hz))
    (ProfileTemplates.transfer_roots_anchors_disjoint p k) (ProfileTemplates.transfer_star p k)
    (informationToRelativeCoefficients a) hg
  have he := informationGraphCodes_edges p k hp a
  refine ⟨n, G, (normalizedHomDensity_lt_iff (informationFCode p k a).graph
    (informationGCode p k a).graph G he.2 he.1).mpr ?_⟩
  rw [homDensity_source_iso _ _ _ (informationFCodeIso p k a),
    homDensity_source_iso _ _ _ (informationGCodeIso p k a)]
  exact hG

theorem information_valid_finite_comparison (hMC : TightModularInput)
    (p k : ℕ) (hp : 0 < p) (a : NonemptySubset (Fin p) → ℚ)
    (ha : InformationInequalityValid a)
    (W : Type) [Fintype W] (G : SimpleGraph W) :
    normalizedHomDensity (informationGCode p k a).graph G ≤
      normalizedHomDensity (informationFCode p k a).graph G := by
  have he := informationGraphCodes_edges p k hp a
  apply (normalizedHomDensity_le_iff (informationGCode p k a).graph
    (informationFCode p k a).graph G (lt_of_lt_of_eq he.2 he.1) he.1.symm).mpr
  cases isEmpty_or_nonempty W with
  | inl hW =>
    letI := hW
    simp only [homDensity_empty_host, le_refl]
  | inr hW =>
    letI := hW
    rw [homDensity_source_iso _ _ _ (informationGCodeIso p k a),
      homDensity_source_iso _ _ _ (informationFCodeIso p k a)]
    exact compiledGraph_le_of_validRelativeInequality (hMC p hp) hp _ _ _ _ G
      (ProfileTemplates.transfer_roots_anchors_disjoint p k)
      ((informationInequalityValid_iff_relative (hMC p hp) a).mp ha)

theorem information_valid_iff_finite_comparison (hMC : TightModularInput)
    (p k : ℕ) (hp : 0 < p) (a : NonemptySubset (Fin p) → ℚ) :
    InformationInequalityValid a ↔
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
        normalizedHomDensity (informationGCode p k a).graph G ≤
          normalizedHomDensity (informationFCode p k a).graph G := by
  constructor
  · exact information_valid_finite_comparison hMC p k hp a
  · intro hv
    by_contra ha
    obtain ⟨n, G, hG⟩ := information_invalid_finite_witness hMC p k hp a ha
    exact (not_le_of_gt hG) (hv (Fin (n + 1)) G)

theorem information_valid_iff_graphon_comparison (hMC : TightModularInput)
    (p k : ℕ) (hp : 0 < p) (a : NonemptySubset (Fin p) → ℚ) :
    InformationInequalityValid a ↔
      ∀ W : Graphon, normalizedGraphonDensity (informationGCode p k a).graph W ≤
        normalizedGraphonDensity (informationFCode p k a).graph W := by
  have he := informationGraphCodes_edges p k hp a
  exact (information_valid_iff_finite_comparison hMC p k hp a).trans
    (normalizedComparison_iff_finite (informationGCode p k a).graph
      (informationFCode p k a).graph (lt_of_lt_of_eq he.2 he.1) he.1.symm).symm

/-- Full thm:transfer for the computed Boolean graph outputs, with all structural
guarantees and both universal-host formulations stated together. -/
theorem information_inequalities_as_graph_comparisons (hMC : TightModularInput)
    (p k : ℕ) (hp : 0 < p) (hk : 0 < k) (a : NonemptySubset (Fin p) → ℚ) :
    InformationOutputGuarantees p k a ∧
      (InformationInequalityValid a ↔
        ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
          normalizedHomDensity (informationGCode p k a).graph G ≤
            normalizedHomDensity (informationFCode p k a).graph G) ∧
      (InformationInequalityValid a ↔
        ∀ W : Graphon, normalizedGraphonDensity (informationGCode p k a).graph W ≤
          normalizedGraphonDensity (informationFCode p k a).graph W) :=
  ⟨information_output_guarantees p k hp hk a,
    information_valid_iff_finite_comparison hMC p k hp a,
    information_valid_iff_graphon_comparison hMC p k hp a⟩

end

#print axioms information_invalid_finite_witness
#print axioms information_inequalities_as_graph_comparisons

end EntropyConesInGraphHomomorphismProfiles


