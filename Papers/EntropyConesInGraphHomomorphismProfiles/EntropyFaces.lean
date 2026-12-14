import Papers.EntropyConesInGraphHomomorphismProfiles.DensityFaceGeometry
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphConeRealizations

/-! # Complete count entropy face and complete density zero section

Both containments use actual finite hosts. The unrestricted density flat face
with its extra ray is assembled separately after graphon approximation.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def nonemptyRelativeEntropyCone : Set (NonemptySubset I → ℝ) :=
  extendNonemptyContinuous ⁻¹' relativeEntropyCone

omit [Fintype I] in
@[simp] theorem restrict_extendNonempty (x : NonemptySubset I → ℝ) :
    restrictNonemptyLinear (extendNonemptyLinear x) = x := by
  funext A
  simp only [restrictNonemptyLinear_apply, extendNonemptyLinear_apply,
    extendNonemptyCoordinates, dif_pos A.2]

theorem entropyTheta_extendNonempty (x : NonemptySubset I → ℝ) :
    entropyTheta (extendNonemptyLinear x) = nonemptyTheta x := by
  simp only [entropyTheta_apply, nonemptyTheta_apply, extendNonemptyLinear_apply]

theorem countEntropyFace_eq_image (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    countEntropyFace H r = countFaceInverse '' nonemptyAlmostEntropicCone := by
  ext y
  constructor
  · intro hy
    obtain ⟨hq, he⟩ := countEntropyFace_parameter_upper H r hI hy
    exact ⟨profileQ y, hq, he⟩
  · rintro ⟨x, hx, rfl⟩
    change extendNonemptyLinear x ∈ almostEntropicCone I at hx
    have hh := countEntropyFace_realization H hH r hk z hz hstar hx
    rw [restrict_extendNonempty] at hh
    simpa only [extendNonemptyLinear_apply, countFaceInverse_apply] using hh

theorem densityZeroSection_eq_image (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    densityZeroSection H r = densityZeroInverse '' nonemptyRelativeEntropyCone := by
  ext y
  constructor
  · intro hy
    obtain ⟨hq, he⟩ := densityZeroSection_parameter_upper hMC H r hI hy
    exact ⟨profileQ y, hq, he⟩
  · rintro ⟨x, hx, rfl⟩
    change extendNonemptyLinear x ∈ relativeEntropyCone at hx
    have hh := densityFlatFace_zeroSection_realization hMC H hH r hk z hz hstar hx
    simpa only [restrict_extendNonempty, entropyTheta_extendNonempty, densityZeroInverse_apply,
      densityZeroSection, Set.mem_setOf_eq]
      using hh

theorem countFaceInverse_preimage (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    countFaceInverse ⁻¹' countEntropyFace H r = nonemptyAlmostEntropicCone := by
  rw [countEntropyFace_eq_image H hH r hk hI z hz hstar]
  exact Set.preimage_image_eq _ countFaceInverse_injective

theorem densityZeroInverse_preimage (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    densityZeroInverse ⁻¹' densityZeroSection H r = nonemptyRelativeEntropyCone := by
  rw [densityZeroSection_eq_image hMC H hH r hk hI z hz hstar]
  exact Set.preimage_image_eq _ densityZeroInverse_injective

theorem mem_relativeEntropy_iff_nonempty (h : Finset I → ℝ) :
    h ∈ relativeEntropyCone ↔
      h ∅ = 0 ∧ restrictNonemptyContinuous h ∈ nonemptyRelativeEntropyCone := by
  constructor
  · intro hh
    refine ⟨relativeEntropyCone_normalized hh, ?_⟩
    change extendNonemptyLinear (restrictNonemptyLinear h) ∈ relativeEntropyCone
    rwa [extend_restrict_normalized h (relativeEntropyCone_normalized hh)]
  · rintro ⟨hz, hh⟩
    change extendNonemptyLinear (restrictNonemptyLinear h) ∈ relativeEntropyCone at hh
    rwa [extend_restrict_normalized h hz] at hh

theorem polyhedral_relativeEntropy_iff :
    IsPolyhedralCone (relativeEntropyCone (I := I)) ↔
      IsPolyhedralCone (nonemptyRelativeEntropyCone (I := I)) := by
  constructor
  · intro h
    exact h.preimage extendNonemptyContinuous
  · intro h
    have he : relativeEntropyCone (I := I) =
        {h | h ∅ = 0} ∩ restrictNonemptyContinuous ⁻¹' nonemptyRelativeEntropyCone := by
      ext h
      exact mem_relativeEntropy_iff_nonempty h
    rw [he]
    exact (isPolyhedralCone_zero_set (ContinuousLinearMap.proj ∅)).inter
      (h.preimage restrictNonemptyContinuous)

theorem nonemptyRelativeEntropyFour_nonpolyhedral
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral) :
    ¬ IsPolyhedralCone (nonemptyRelativeEntropyCone (I := Fin 4)) :=
  fun h => relativeEntropyFour_nonpolyhedral hMC hNP (polyhedral_relativeEntropy_iff.mpr h)

theorem countLogCone_nonpolyhedral_four (hNP : AlmostEntropicFourNonpolyhedral)
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (r : (Fin 4 × Fin k) ↪ V)
    (hk : 0 < k) (z : V) (hz : z ∉ Set.range r)
    (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) := by
  apply not_polyhedral_of_exposed_preimage (countEntropyFace_exposed H r (by decide))
    countFaceInverse.toContinuousLinearMap
  change ¬ IsPolyhedralCone (countFaceInverse ⁻¹' countEntropyFace H r)
  rw [countFaceInverse_preimage H hH r hk (by decide) z hz hstar]
  exact hNP

theorem densityLogCone_nonpolyhedral_four
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral)
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (r : (Fin 4 × Fin k) ↪ V)
    (hk : 0 < k) (z : V) (hz : z ∉ Set.range r)
    (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (hroot : H.IsIndepSet (Set.range r)) :
    ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (ProfileIndex (Fin 4) → ℝ)) := by
  apply not_polyhedral_of_exposed_preimage (densityZeroSection_exposed H r (by decide) hroot)
    densityZeroInverse.toContinuousLinearMap
  change ¬ IsPolyhedralCone (densityZeroInverse ⁻¹' densityZeroSection H r)
  rw [densityZeroInverse_preimage (hMC 4 (by decide)) H hH r hk (by decide) z hz hstar]
  exact nonemptyRelativeEntropyFour_nonpolyhedral hMC hNP

end

#print axioms countEntropyFace_eq_image
#print axioms densityZeroSection_eq_image
#print axioms countLogCone_nonpolyhedral_four
#print axioms densityLogCone_nonpolyhedral_four

end EntropyConesInGraphHomomorphismProfiles

