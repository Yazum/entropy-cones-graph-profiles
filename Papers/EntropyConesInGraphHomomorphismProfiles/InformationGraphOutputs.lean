import Papers.EntropyConesInGraphHomomorphismProfiles.ComputableComparisonOutput
import Papers.EntropyConesInGraphHomomorphismProfiles.InformationValidity
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphStructureIso

/-! # The fixed-template algorithm and the structural guarantees on its outputs -/

namespace EntropyConesInGraphHomomorphismProfiles

instance transferGraph_decidableAdj (p k : ℕ) :
    DecidableRel (ProfileTemplates.transferGraph p k).Adj := by
  unfold ProfileTemplates.transferGraph RigidTemplateSearch.template
  infer_instance

instance transferAnchorSet_decidable (p k : ℕ) :
    DecidablePred (· ∈ Set.range (ProfileTemplates.transferAnchors p k)) :=
  fun v => inferInstanceAs (Decidable (∃ i : Fin k, ProfileTemplates.transferAnchors p k i = v))

/-- The complete executable reduction: a finite search for the fixed template,
the rational coefficient transpose, denominator clearing, and Boolean graph codes.
The first output is F and the second is G in the manuscript's F ≥ G convention. -/
def informationGraphCodes (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    FiniteGraphCode × FiniteGraphCode :=
  comparisonGraphCodes (ProfileTemplates.transferGraph p k)
    (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
    (informationToRelativeCoefficients a)

def informationFCode (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  (informationGraphCodes p k a).1

def informationGCode (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  (informationGraphCodes p k a).2

/-- The component bound depends only on p and k, through the fixed template. -/
def informationComponentBound (p k : ℕ) : ℕ :=
  (1 + 2 * Fintype.card (NonemptySubset (Fin p))) * ProfileTemplates.transferOrder p k

open scoped Classical
noncomputable section

def informationFCodeIso (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    (informationFCode p k a).graph ≃g
      compiledRightGraph (ProfileTemplates.transferGraph p k)
        (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
        (informationToRelativeCoefficients a) :=
  compiledRightCodeIso _ _ _ _

def informationGCodeIso (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    (informationGCode p k a).graph ≃g
      compiledLeftGraph (ProfileTemplates.transferGraph p k)
        (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
        (informationToRelativeCoefficients a) :=
  compiledLeftCodeIso _ _ _ _

theorem informationFCode_connectivity (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    VertexConnectivityExactly (informationFCode p k a).graph k := by
  have h := compiledGraph_connectivity (ProfileTemplates.transferGraph p k)
    (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
    (RationalMonomial.rightMultiplicity (comparisonCoefficients (informationToRelativeCoefficients a)))
    k (ProfileTemplates.transferGraph_vertexConnected p k)
    (ProfileTemplates.transfer_anchorSet_ncard p k) (ProfileTemplates.transferRow p k)
    (fun hz => ProfileTemplates.transferRow_not_roots_or_anchors p k (Or.inr hz))
  exact h.iso (informationFCodeIso p k a).symm

theorem informationGCode_connectivity (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    VertexConnectivityExactly (informationGCode p k a).graph k := by
  have h := compiledGraph_connectivity (ProfileTemplates.transferGraph p k)
    (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
    (RationalMonomial.leftMultiplicity (comparisonCoefficients (informationToRelativeCoefficients a)))
    k (ProfileTemplates.transferGraph_vertexConnected p k)
    (ProfileTemplates.transfer_anchorSet_ncard p k) (ProfileTemplates.transferRow p k)
    (fun hz => ProfileTemplates.transferRow_not_roots_or_anchors p k (Or.inr hz))
  exact h.iso (informationGCodeIso p k a).symm

def informationFCode_core (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    CoreRetract (ProfileTemplates.transferGraph p k) (informationFCode p k a).graph :=
  (compiledGraph_coreRetract (ProfileTemplates.transferGraph p k) _ _ _
    (ProfileTemplates.transferGraph_rigid p k)).iso (informationFCodeIso p k a).symm

def informationGCode_core (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    CoreRetract (ProfileTemplates.transferGraph p k) (informationGCode p k a).graph :=
  (compiledGraph_coreRetract (ProfileTemplates.transferGraph p k) _ _ _
    (ProfileTemplates.transferGraph_rigid p k)).iso (informationGCodeIso p k a).symm

theorem informationFCode_components (p k : ℕ) (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ) :
    ∃ cut : Finset (Fin (informationFCode p k a).order), cut.card = k ∧
      ∀ C : ((informationFCode p k a).graph.induce (cut : Set _)ᶜ).ConnectedComponent,
        C.supp.ncard ≤ informationComponentBound p k := by
  apply cut_component_bound_iso (informationFCodeIso p k a).symm
  simpa only [ProfileTemplates.transfer_anchorSet_ncard, informationComponentBound, Nat.card_fin] using
    compiledGraph_cut_components (ProfileTemplates.transferGraph p k)
      (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
      (RationalMonomial.rightMultiplicity (comparisonCoefficients (informationToRelativeCoefficients a))) hp

theorem informationGCode_components (p k : ℕ) (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ) :
    ∃ cut : Finset (Fin (informationGCode p k a).order), cut.card = k ∧
      ∀ C : ((informationGCode p k a).graph.induce (cut : Set _)ᶜ).ConnectedComponent,
        C.supp.ncard ≤ informationComponentBound p k := by
  apply cut_component_bound_iso (informationGCodeIso p k a).symm
  simpa only [ProfileTemplates.transfer_anchorSet_ncard, informationComponentBound, Nat.card_fin] using
    compiledGraph_cut_components (ProfileTemplates.transferGraph p k)
      (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
      (RationalMonomial.leftMultiplicity (comparisonCoefficients (informationToRelativeCoefficients a))) hp


/-- Both finite Boolean outputs have the same strictly positive edge count. -/
theorem informationGraphCodes_edges (p k : ℕ) (hp : 0 < p)
    (a : NonemptySubset (Fin p) → ℚ) :
    (informationFCode p k a).graph.edgeSet.ncard =
      (informationGCode p k a).graph.edgeSet.ncard ∧
    0 < (informationFCode p k a).graph.edgeSet.ncard := by
  have h := compiled_equal_positive_edges (ProfileTemplates.transferGraph p k)
    (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
    (informationToRelativeCoefficients a)
    (ProfileTemplates.transfer_roots_anchors_independent p k)
    (ProfileTemplates.transfer_edges_pos p k hp)
  have hF : (informationFCode p k a).graph.edgeSet.ncard =
      (compiledRightGraph (ProfileTemplates.transferGraph p k)
        (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
        (informationToRelativeCoefficients a)).edgeSet.ncard :=
    Nat.card_congr (informationFCodeIso p k a).mapEdgeSet
  have hG : (informationGCode p k a).graph.edgeSet.ncard =
      (compiledLeftGraph (ProfileTemplates.transferGraph p k)
        (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
        (informationToRelativeCoefficients a)).edgeSet.ncard :=
    Nat.card_congr (informationGCodeIso p k a).mapEdgeSet
  have he : (informationFCode p k a).graph.edgeSet.ncard =
      (informationGCode p k a).graph.edgeSet.ncard ∧
      0 < (informationFCode p k a).graph.edgeSet.ncard := by
    rw [hF, hG]
    exact ⟨h.1.symm, h.1 ▸ h.2⟩
  exact he

instance informationFCode_nonempty (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    Nonempty (Fin (informationFCode p k a).order) :=
  ⟨(informationFCode_core p k a).inclusion (ProfileTemplates.transferRow p k)⟩

instance informationGCode_nonempty (p k : ℕ) (a : NonemptySubset (Fin p) → ℚ) :
    Nonempty (Fin (informationGCode p k a).order) :=
  ⟨(informationGCode_core p k a).inclusion (ProfileTemplates.transferRow p k)⟩

theorem informationFCode_connected (p k : ℕ) (hk : 0 < k)
    (a : NonemptySubset (Fin p) → ℚ) : (informationFCode p k a).graph.Connected :=
  (informationFCode_connectivity p k a).1.connected hk

theorem informationGCode_connected (p k : ℕ) (hk : 0 < k)
    (a : NonemptySubset (Fin p) → ℚ) : (informationGCode p k a).graph.Connected :=
  (informationGCode_connectivity p k a).1.connected hk

end

#print axioms informationGraphCodes
#print axioms informationFCode_connectivity
#print axioms informationGCode_core
#print axioms informationFCode_components

end EntropyConesInGraphHomomorphismProfiles



