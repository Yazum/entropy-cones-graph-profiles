import Papers.EntropyConesInGraphHomomorphismProfiles.DensityConstantRay
import Papers.EntropyConesInGraphHomomorphismProfiles.DensityRayCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonConeApproximation

/-! # The complete exposed density face, including its extra ray -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

/-- The unit extra ray is obtained from a constant graphon and the proved
finite-host approximation theorem, without adding graphon generators. -/
theorem density_unitRay_mem_cone (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    flatProfile (1, (0 : NonemptySubset I → ℝ)) ∈ densityLogCone (profileGraph H r) := by
  have hh := (densityRayGraphon H).densityLogVector_mem_cone (profileGraph H r)
    (fun a => densityRayGraphon_homDensity_pos H (profileGraph H r a))
  change (fun a => -Real.log ((densityRayGraphon H).homDensity (profileGraph H r a))) ∈ _ at hh
  rwa [densityRayGraphon_profileLog H r hroot he] at hh

/-- Every allowable nonnegative extra coordinate is attained in the ordinary
finite-host cone; the reverse containment uses the established entropy upper bound. -/
theorem densityFlatFace_eq_image (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    densityFlatFace H r =
      densityFaceInverse '' (nonemptyRelativeEntropyCone ×ˢ Set.Ici (0 : ℝ)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hx, ha, hh⟩ := densityFlatFace_parameter_upper hMC H r hI hroot hy
    exact ⟨densityFaceForward y, ⟨hx, ha⟩, hh⟩
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, rfl⟩
    have hx0 : densityZeroInverse x ∈ densityZeroSection H r := by
      rw [densityZeroSection_eq_image hMC H hH r hk hI z hz hstar]
      exact ⟨x, hx, rfl⟩
    rw [densityFaceInverse_split]
    refine ⟨(densityLogCone (profileGraph H r)).add_mem hx0.1.1
      ((densityLogCone (profileGraph H r)).smul_mem (density_unitRay_mem_cone H r hroot he) ha),
      ?_, ?_⟩
    · simp [densityProfileU, densityZeroInverse_apply]
    · simp [densityProfileV, densityZeroInverse_apply]

/-- The entire density exposed face is linearly isomorphic to Γ × ℝ≥0 under
the explicit rational map, not merely its zero section. -/
theorem densityEntropyRayFace_eq_image (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    densityFlatFace H r =
      densityEntropyRayInverse '' (nonemptyAlmostEntropicCone ×ˢ Set.Ici (0 : ℝ)) := by
  rw [densityFlatFace_eq_image hMC H hH r hk hI z hz hstar hroot he]
  ext y
  constructor
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, rfl⟩
    refine ⟨(nonemptyEntropyRelativeRealEquiv x, a), ⟨?_, ha⟩, ?_⟩
    · apply (nonemptyEntropyRelative_mem_iff hMC _).mp
      simpa only [nonemptyEntropyRelative_involutive] using hx
    · change densityFaceInverse (nonemptyEntropyRelativeRealEquiv
        (nonemptyEntropyRelativeRealEquiv x), a) = densityFaceInverse (x, a)
      rw [nonemptyEntropyRelative_involutive]
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, rfl⟩
    exact ⟨(nonemptyEntropyRelativeRealEquiv x, a),
      ⟨(nonemptyEntropyRelative_mem_iff hMC x).mpr hx, ha⟩, rfl⟩

theorem densityEntropyRayFace_exposed (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex I → ℝ))
      (densityEntropyRayInverse '' (nonemptyAlmostEntropicCone ×ˢ Set.Ici (0 : ℝ))) := by
  rw [← densityEntropyRayFace_eq_image hMC H hH r hk hI z hz hstar hroot he]
  exact densityFlatFace_exposed H r hI

/-- Setting the ray coordinate to zero recovers exactly the previous complete
entropy section of the same density cone. -/
theorem densityZeroSection_eq_entropyRay_zero (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    densityZeroSection H r =
      densityEntropyRayInverse '' (nonemptyAlmostEntropicCone ×ˢ ({0} : Set ℝ)) := by
  rw [densityEntropyFace_eq_image hMC H hH r hk hI z hz hstar]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, rfl⟩, densityEntropyRayInverse_zero x⟩
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, rfl⟩
    have hzero : a = 0 := ha
    subst a
    exact ⟨x, hx, (densityEntropyRayInverse_zero x).symm⟩


/-- Together with densityEntropyRayEquiv, this is the exact cone-membership
specification of the linear isomorphism onto the full exposed face. -/
theorem densityEntropyRayInverse_preimage (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    densityEntropyRayInverse ⁻¹' densityFlatFace H r =
      nonemptyAlmostEntropicCone ×ˢ Set.Ici (0 : ℝ) := by
  rw [densityEntropyRayFace_eq_image hMC H hH r hk hI z hz hstar hroot he]
  exact Set.preimage_image_eq _ densityEntropyRayInverse_injective
end

#print axioms density_unitRay_mem_cone
#print axioms densityEntropyRayFace_eq_image
#print axioms densityEntropyRayFace_exposed
#print axioms densityZeroSection_eq_entropyRay_zero

end EntropyConesInGraphHomomorphismProfiles

