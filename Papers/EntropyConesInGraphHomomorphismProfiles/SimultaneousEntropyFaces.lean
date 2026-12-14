import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaceIsomorphisms
import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileTemplateExistence

/-! # Simultaneous entropy faces and simultaneous nonpolyhedrality

These are the two entropy-face assertions of thm:main and all of cor:nonpoly.
The additional density ray is proved in a separate endpoint.
-/

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- One actual ordinary graph family carries both complete entropy faces.
The displayed maps have explicit rational formulas and proved left inverses
in FaceCoordinates and EntropyFaceIsomorphisms. -/
theorem simultaneous_entropy_faces (hMC : TightModularInput) (p k : ℕ)
    (hp : 0 < p) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n),
      (∀ a, VertexConnectedAtLeast (profileGraph H r a) k) ∧
      Fintype.card (ProfileIndex (Fin p)) = 2 ^ p + 2 ∧
      IsExposedConeFace (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin p) → ℝ))
        (countFaceInverse '' nonemptyAlmostEntropicCone) ∧
      IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin p) → ℝ))
        (densityEntropyInverse '' nonemptyAlmostEntropicCone) ∧
      Function.LeftInverse profileQ (countFaceInverse (I := Fin p) (K := ℝ)) ∧
      Function.LeftInverse densityEntropyForward (densityEntropyInverse (I := Fin p)) := by
  obtain ⟨n, H, r, z, hH, hconn, hroot, hz, hstar, _he⟩ := exists_profile_template p k hp hk
  have hI : 0 < Fintype.card (Fin p) := by simpa using hp
  refine ⟨n, H, r, profileGraph_vertexConnectedAtLeast H r hconn, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (profileIndex_card (I := Fin p))
  · rw [← countEntropyFace_eq_image H hH r hk hI z hz hstar]
    exact countEntropyFace_exposed H r hI
  · rw [← densityEntropyFace_eq_image (hMC p hp) H hH r hk hI z hz hstar]
    exact densityZeroSection_exposed H r hI hroot
  · exact profileQ_countFaceInverse
  · exact densityEntropyForward_inverse

/-- Corollary nonpoly: at most eighteen observations, the same family in both
cones, and any prescribed positive vertex-connectivity lower bound. -/
theorem simultaneous_nonpolyhedrality (hMC : TightModularInput)
    (hNP : AlmostEntropicFourNonpolyhedral) (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin 4 × Fin k) ↪ Fin n),
      (∀ a, VertexConnectedAtLeast (profileGraph H r a) k) ∧
      Fintype.card (ProfileIndex (Fin 4)) = 18 ∧
      ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) ∧
      ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) := by
  obtain ⟨n, H, r, z, hH, hconn, hroot, hz, hstar, _he⟩ :=
    exists_profile_template 4 k (by decide) hk
  refine ⟨n, H, r, profileGraph_vertexConnectedAtLeast H r hconn, ?_, ?_, ?_⟩
  · rw [profileIndex_card]
    norm_num
  · exact countLogCone_nonpolyhedral_four hNP H hH r hk z hz hstar
  · exact densityLogCone_nonpolyhedral_four hMC hNP H hH r hk z hz hstar hroot

end

#print axioms simultaneous_entropy_faces
#print axioms simultaneous_nonpolyhedrality

end EntropyConesInGraphHomomorphismProfiles

