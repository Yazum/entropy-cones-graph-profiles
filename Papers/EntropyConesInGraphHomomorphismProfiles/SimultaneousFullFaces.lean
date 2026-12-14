import Papers.EntropyConesInGraphHomomorphismProfiles.DensityFullFace
import Papers.EntropyConesInGraphHomomorphismProfiles.SimultaneousEntropyFaces

/-! # The full simultaneous count and density faces of the main theorem

The same actual finite family carries Γ in the count cone, Γ × ℝ≥0 in the
density cone, and Γ × {0} as the density zero section. All coordinate maps
have explicit rational formulas in the imported coordinate modules.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- The central template embeds into every actual observation vertex type. -/
def profileCentralEmbedding {I V : Type} {k : ℕ} (r : (I × Fin k) ↪ V)
    (a : ProfileIndex I) : V ↪ profileVertex r a := by
  rcases a with u | (A | j)
  · exact Function.Embedding.refl V
  · exact TemplateGluing.copyVertex (fun _ : Unit => rootGroupSet r A.1) none
  · exact TemplateGluing.copyVertex
      (fun q : NonemptySubset I × Fin (j.1 + 1) => rootGroupSet r q.1.1) none

/-- A nonempty root group and the additional row vertex force the strict
order bound in the standard definition of k-vertex-connected. -/
theorem template_card_gt_connectivity {I V : Type} [Fintype I] [Fintype V] {k : ℕ}
    (r : (I × Fin k) ↪ V) (hI : 0 < Fintype.card I) (z : V) (hz : z ∉ Set.range r) :
    k < Nat.card V := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
  let a : Fin k ↪ V := ⟨fun t => r (i, t), fun s t h => congrArg Prod.snd (r.injective h)⟩
  have hz' : z ∉ Set.range a := by
    rintro ⟨t, ht⟩
    exact hz ⟨(i, t), ht⟩
  have hc := Nat.card_le_card_of_injective (TableHost.distinguishedEmbedding a z hz')
    (TableHost.distinguishedEmbedding a z hz').injective
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hc ⊢
  omega

theorem profileVertex_card_gt_connectivity {I V : Type} [Fintype I] [Fintype V] {k : ℕ}
    (r : (I × Fin k) ↪ V) (hI : 0 < Fintype.card I) (z : V) (hz : z ∉ Set.range r)
    (a : ProfileIndex I) : k < Nat.card (profileVertex r a) :=
  (template_card_gt_connectivity r hI z hz).trans_le
    (Nat.card_le_card_of_injective (profileCentralEmbedding r a) (profileCentralEmbedding r a).injective)

/-- Full thm:main, including the density extra ray and the coincident zero
section, on one family of at most 2^p+2 observations with the prescribed
positive connectivity lower bound. -/
theorem simultaneous_full_entropy_faces (hMC : TightModularInput) (p k : ℕ)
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
      Function.LeftInverse densityEntropyRayForward (densityEntropyRayInverse (I := Fin p) (K := ℝ)) := by
  obtain ⟨n, H, r, z, hH, hconn, hroot, hz, hstar, he⟩ := exists_profile_template p k hp hk
  have hI : 0 < Fintype.card (Fin p) := by simpa using hp
  refine ⟨n, H, r, profileGraph_vertexConnectedAtLeast H r hconn,
    profileVertex_card_gt_connectivity r hI z hz, ?_,
    countEntropyFace_eq_image H hH r hk hI z hz hstar,
    densityEntropyRayFace_eq_image (hMC p hp) H hH r hk hI z hz hstar hroot he,
    densityZeroSection_eq_entropyRay_zero (hMC p hp) H hH r hk hI z hz hstar,
    countEntropyFace_exposed H r hI, densityFlatFace_exposed H r hI,
    densityZeroSection_exposed H r hI hroot, profileQ_countFaceInverse,
    densityEntropyRayForward_inverse⟩
  simpa using (profileIndex_card (I := Fin p))


/-- The simultaneous nonpolyhedrality corollary with the standard strict
vertex-order condition stated explicitly for every observed graph. -/
theorem simultaneous_full_nonpolyhedrality (hMC : TightModularInput)
    (hNP : AlmostEntropicFourNonpolyhedral) (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin 4 × Fin k) ↪ Fin n),
      (∀ a, VertexConnectedAtLeast (profileGraph H r a) k) ∧
      (∀ a, k < Nat.card (profileVertex r a)) ∧
      Fintype.card (ProfileIndex (Fin 4)) = 18 ∧
      ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) ∧
      ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) := by
  obtain ⟨n, H, r, z, hH, hconn, hroot, hz, hstar, _he⟩ :=
    exists_profile_template 4 k (by decide) hk
  refine ⟨n, H, r, profileGraph_vertexConnectedAtLeast H r hconn,
    profileVertex_card_gt_connectivity r (by simp) z hz, ?_,
    countLogCone_nonpolyhedral_four hNP H hH r hk z hz hstar,
    densityLogCone_nonpolyhedral_four hMC hNP H hH r hk z hz hstar hroot⟩
  rw [profileIndex_card]
  norm_num
end

#print axioms simultaneous_full_entropy_faces
#print axioms simultaneous_full_nonpolyhedrality

end EntropyConesInGraphHomomorphismProfiles

