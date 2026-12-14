import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.AmbientCharts
import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.BitCoordinates

/-! # One ordinary family and two fixed exposed faces -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section

variable {p k n : ℕ}

structure FixedFaces (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n) : Prop where
  connected : ∀ a, VertexConnectedAtLeast (profileGraph H r a) k
  large : ∀ a, k < Nat.card (profileVertex r a)
  size : Fintype.card (Slots p) = 2 ^ p + 2
  raw : IsExposedConeFace (countLogCone (profileGraph H r) : Set (Slots p → ℝ))
    (countEntropyFace H r)
  density : IsExposedConeFace (densityLogCone (profileGraph H r) : Set (Slots p → ℝ))
    (densityZeroSection H r)
  countChart : Nonempty (Chart (entropyCone p : Set (Subsets p → ℝ)) (countEntropyFace H r))
  densityChart : Nonempty (Chart (entropyCone p : Set (Subsets p → ℝ)) (densityZeroSection H r))

theorem fixed_faces (hp : 0 < p) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n), FixedFaces H r := by
  obtain ⟨n,H,r,hc,ho,hs,hR,_,hD,hre,_,hde,hl,_⟩ :=
    simultaneous_full_entropy_faces_verified p k hp hk
  refine ⟨n,H,r,hc,ho,hs,hre,hde,?_,?_⟩
  · obtain ⟨P,hP⟩ := read_rational_map (profileQ (I := Fin p))
      (profileQ (K := ℚ)) profileQ_ratCast
    obtain ⟨B,hB⟩ := read_rational_map (countFaceInverse (I := Fin p))
      (countFaceInverse (K := ℚ)) countFaceInverse_ratCast
    exact ⟨P,B,by rw [hB,entropyCone_eq,hR],by rw [hP,hB]; exact hl⟩
  · obtain ⟨P,hP⟩ := read_rational_map (densityEntropyForward (I := Fin p))
      _ densityEntropyForward_ratCast
    obtain ⟨B,hB⟩ := read_rational_map (densityEntropyInverse (I := Fin p))
      _ densityEntropyInverse_ratCast
    refine ⟨P,B,?_,?_⟩
    · rw [hB,entropyCone_eq,hD]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(x,0),⟨hx,rfl⟩,densityEntropyRayInverse_zero x⟩
      rintro ⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩
      have h : a = 0 := ha
      subst a
      exact ⟨x,hx,(densityEntropyRayInverse_zero x).symm⟩
    · rw [hP,hB]
      exact densityEntropyForward_inverse

end
end EntropyConesInGraphHomomorphismProfiles.Applications
