import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalTightDecomposition
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyhedrality
import Papers.EntropyConesInGraphHomomorphismProfiles.SimultaneousFullFaces
import Papers.EntropyConesInGraphHomomorphismProfiles.InformationTransfer
import Papers.EntropyConesInGraphHomomorphismProfiles.CorollaryFiniteTests

/-! # The four paper endpoints with both former external inputs discharged

These declarations retain the exact conclusions of the conditional v1 API.
The two entropy-cone facts are supplied by locally kernel-checked proofs.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

theorem simultaneous_full_entropy_faces_verified (p k : ℕ)
    (hp : 0 < p) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n),
      (∀ a, VertexConnectedAtLeast (profileGraph H r a) k) ∧
      (∀ a, k < Nat.card (profileVertex r a)) ∧
      Fintype.card (ProfileIndex (Fin p)) = 2 ^ p + 2 ∧
      countEntropyFace H r = countFaceInverse '' nonemptyAlmostEntropicCone ∧
      densityFlatFace H r =
        densityEntropyRayInverse '' (nonemptyAlmostEntropicCone ×ˢ Set.Ici (0 : ℝ)) ∧
      densityZeroSection H r =
        densityEntropyRayInverse '' (nonemptyAlmostEntropicCone ×ˢ ({0} : Set ℝ)) ∧
      IsExposedConeFace (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin p) → ℝ))
        (countEntropyFace H r) ∧
      IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin p) → ℝ))
        (densityFlatFace H r) ∧
      IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin p) → ℝ))
        (densityZeroSection H r) ∧
      Function.LeftInverse profileQ (countFaceInverse (I := Fin p) (K := ℝ)) ∧
      Function.LeftInverse densityEntropyRayForward
        (densityEntropyRayInverse (I := Fin p) (K := ℝ)) :=
  simultaneous_full_entropy_faces tightModularInput p k hp hk

theorem simultaneous_full_nonpolyhedrality_verified (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin 4 × Fin k) ↪ Fin n),
      (∀ a, VertexConnectedAtLeast (profileGraph H r a) k) ∧
      (∀ a, k < Nat.card (profileVertex r a)) ∧
      Fintype.card (ProfileIndex (Fin 4)) = 18 ∧
      ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) ∧
      ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) :=
  simultaneous_full_nonpolyhedrality tightModularInput almostEntropicFourNonpolyhedral k hk

theorem information_inequalities_as_graph_comparisons_verified
    (p k : ℕ) (hp : 0 < p) (hk : 0 < k) (a : NonemptySubset (Fin p) → ℚ) :
    InformationOutputGuarantees p k a ∧
      (InformationInequalityValid a ↔
        ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
          normalizedHomDensity (informationGCode p k a).graph G ≤
            normalizedHomDensity (informationFCode p k a).graph G) ∧
      (InformationInequalityValid a ↔
        ∀ W : Graphon, normalizedGraphonDensity (informationGCode p k a).graph W ≤
          normalizedGraphonDensity (informationFCode p k a).graph W) :=
  information_inequalities_as_graph_comparisons tightModularInput p k hp hk a

theorem no_bounded_order_test_verified (k : ℕ) (hk : 0 < k) (N : ℕ) :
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
          normalizedHomDensity (informationGCode 4 k a).graph G :=
  no_bounded_order_test tightModularInput almostEntropicFourNonpolyhedral k hk N

#print axioms simultaneous_full_entropy_faces_verified
#print axioms simultaneous_full_nonpolyhedrality_verified
#print axioms information_inequalities_as_graph_comparisons_verified
#print axioms no_bounded_order_test_verified

end
end EntropyConesInGraphHomomorphismProfiles
