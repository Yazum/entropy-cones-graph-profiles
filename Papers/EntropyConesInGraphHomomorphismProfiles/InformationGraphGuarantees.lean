import Papers.EntropyConesInGraphHomomorphismProfiles.InformationGraphOutputs

/-! # The structural specification of the executable output pair -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- Every field refers to the actual finite Boolean output of the algorithm.
The template and component bound are fixed before the input coefficients. -/
structure InformationOutputGuarantees (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) : Prop where
  connectedF : (informationFCode p k a).graph.Connected
  connectedG : (informationGCode p k a).graph.Connected
  equalEdges : (informationFCode p k a).graph.edgeSet.ncard =
    (informationGCode p k a).graph.edgeSet.ncard
  positiveEdges : 0 < (informationFCode p k a).graph.edgeSet.ncard
  connectivityF : VertexConnectivityExactly (informationFCode p k a).graph k
  connectivityG : VertexConnectivityExactly (informationGCode p k a).graph k
  commonCoreF : Nonempty (CoreRetract (ProfileTemplates.transferGraph p k) (informationFCode p k a).graph)
  commonCoreG : Nonempty (CoreRetract (ProfileTemplates.transferGraph p k) (informationGCode p k a).graph)
  componentsF : ∃ cut : Finset (Fin (informationFCode p k a).order), cut.card = k ∧
    ∀ C : ((informationFCode p k a).graph.induce (cut : Set _)ᶜ).ConnectedComponent,
      C.supp.ncard ≤ informationComponentBound p k
  componentsG : ∃ cut : Finset (Fin (informationGCode p k a).order), cut.card = k ∧
    ∀ C : ((informationGCode p k a).graph.induce (cut : Set _)ᶜ).ConnectedComponent,
      C.supp.ncard ≤ informationComponentBound p k

theorem information_output_guarantees (p k : ℕ) (hp : 0 < p) (hk : 0 < k)
    (a : NonemptySubset (Fin p) → ℚ) : InformationOutputGuarantees p k a where
  connectedF := informationFCode_connected p k hk a
  connectedG := informationGCode_connected p k hk a
  equalEdges := (informationGraphCodes_edges p k hp a).1
  positiveEdges := (informationGraphCodes_edges p k hp a).2
  connectivityF := informationFCode_connectivity p k a
  connectivityG := informationGCode_connectivity p k a
  commonCoreF := ⟨informationFCode_core p k a⟩
  commonCoreG := ⟨informationGCode_core p k a⟩
  componentsF := informationFCode_components p k hp a
  componentsG := informationGCode_components p k hp a

end

#print axioms information_output_guarantees

end EntropyConesInGraphHomomorphismProfiles


