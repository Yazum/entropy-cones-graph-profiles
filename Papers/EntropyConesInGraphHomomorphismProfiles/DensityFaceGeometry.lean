import Papers.EntropyConesInGraphHomomorphismProfiles.FaceCoordinates

/-! # The density zero section is exposed in the full cone -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def densityEllPenalty : (ProfileIndex I → ℝ) →ₗ[ℝ] ℝ :=
  profileEll + (Fintype.card I : ℝ) • densityProfileU +
    (3 * (Fintype.card I : ℝ) / 2) • densityProfileV

@[simp] theorem densityEllPenalty_apply (y : ProfileIndex I → ℝ) :
    densityEllPenalty y = profileEll y + (Fintype.card I : ℝ) * densityProfileU y +
      (3 * (Fintype.card I : ℝ) / 2) * densityProfileV y := rfl

theorem densityLogCone_ellPenalty_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) (hroot : H.IsIndepSet (Set.range r))
    {y : ProfileIndex I → ℝ} (hy : y ∈ densityLogCone (profileGraph H r)) :
    0 ≤ densityEllPenalty y := by
  apply closedConicHull_nonneg _ densityEllPenalty.toContinuousLinearMap ?_ y hy
  rintro _ ⟨W, _, _, G, hG, rfl⟩
  exact densityProfile_ellPenalty_nonneg H r G
    ((profileGraph_positive_iff H r G).mp hG) hI hroot

theorem densityFlatFace_ell_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) (hroot : H.IsIndepSet (Set.range r))
    {y : ProfileIndex I → ℝ} (hy : y ∈ densityFlatFace H r) : 0 ≤ profileEll y := by
  have hh := densityLogCone_ellPenalty_nonneg H r hI hroot hy.1
  simpa only [densityEllPenalty_apply, hy.2.1, hy.2.2, mul_zero, add_zero] using hh

def densityZeroSection (H : SimpleGraph V) (r : (I × Fin k) ↪ V) : Set (ProfileIndex I → ℝ) :=
  {y | y ∈ densityFlatFace H r ∧ profileEll y = 0}

theorem densityZeroSection_exposed (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) (hroot : H.IsIndepSet (Set.range r)) :
    IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex I → ℝ))
      (densityZeroSection H r) := by
  refine ⟨(densityProfileU + densityProfileV + densityEllPenalty).toContinuousLinearMap, ?_, ?_⟩
  · intro y hy
    have hn := densityLogCone_penalties_nonneg H r hI hy
    exact add_nonneg (add_nonneg hn.1 hn.2) (densityLogCone_ellPenalty_nonneg H r hI hroot hy)
  · ext y
    change ((y ∈ densityLogCone (profileGraph H r) ∧ densityProfileU y = 0 ∧
      densityProfileV y = 0) ∧ profileEll y = 0) ↔
      y ∈ densityLogCone (profileGraph H r) ∧
        densityProfileU y + densityProfileV y + densityEllPenalty y = 0
    constructor
    · rintro ⟨⟨hy, hu, hv⟩, he⟩
      exact ⟨hy, by simp only [densityEllPenalty_apply, hu, hv, he, mul_zero, add_zero]⟩
    · rintro ⟨hy, hz⟩
      have hn := densityLogCone_penalties_nonneg H r hI hy
      have hp := densityLogCone_ellPenalty_nonneg H r hI hroot hy
      have hu : densityProfileU y = 0 := by linarith [hn.1, hn.2]
      have hv : densityProfileV y = 0 := by linarith [hn.1, hn.2]
      refine ⟨⟨hy, hu, hv⟩, ?_⟩
      simpa only [densityEllPenalty_apply, hu, hv, mul_zero, add_zero, zero_add] using hz

theorem densityFaceInverse_forward_of_flat (y : ProfileIndex I → ℝ)
    (hy : flatProfile (profileBase y, profileQ y) = y) :
    densityFaceInverse (densityFaceForward y) = y := by
  rw [← hy]
  change densityFaceInverse (profileQ (flatProfile _), profileEll (flatProfile _)) = _
  simp only [profileQ_flat, profileEll_flat, densityFaceInverse_apply]
  congr 1
  apply Prod.ext
  · ring
  · rfl

theorem densityFlatFace_parameter_upper (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) (hroot : H.IsIndepSet (Set.range r))
    {y : ProfileIndex I → ℝ} (hy : y ∈ densityFlatFace H r) :
    extendNonemptyLinear (densityFaceForward y).1 ∈ relativeEntropyCone ∧
      0 ≤ (densityFaceForward y).2 ∧ densityFaceInverse (densityFaceForward y) = y := by
  obtain ⟨hq, hflat⟩ := densityFlatFace_upper hMC H r hI hy
  exact ⟨hq, densityFlatFace_ell_nonneg H r hI hroot hy, densityFaceInverse_forward_of_flat y hflat⟩

theorem densityZeroSection_parameter_upper (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) {y : ProfileIndex I → ℝ}
    (hy : y ∈ densityZeroSection H r) :
    extendNonemptyLinear (profileQ y) ∈ relativeEntropyCone ∧ densityZeroInverse (profileQ y) = y := by
  obtain ⟨hq, hflat⟩ := densityFlatFace_upper hMC H r hI hy.1
  refine ⟨hq, ?_⟩
  have hh := densityFaceInverse_forward_of_flat y hflat
  change densityFaceInverse (profileQ y, profileEll y) = y at hh
  rw [hy.2] at hh
  simpa only [densityFaceInverse_apply, add_zero, densityZeroInverse_apply] using hh

theorem countEntropyFace_parameter_upper (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) {y : ProfileIndex I → ℝ}
    (hy : y ∈ countEntropyFace H r) :
    extendNonemptyLinear (profileQ y) ∈ almostEntropicCone I ∧ countFaceInverse (profileQ y) = y := by
  obtain ⟨hq, hd, hflat⟩ := countEntropyFace_upper H r hI hy
  refine ⟨hq, ?_⟩
  rw [hd] at hflat
  exact hflat

end

#print axioms densityZeroSection_exposed
#print axioms densityFlatFace_parameter_upper
#print axioms densityZeroSection_parameter_upper

end EntropyConesInGraphHomomorphismProfiles

