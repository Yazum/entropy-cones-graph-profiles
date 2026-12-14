import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.FixedFaces

/-! # Theorem 1.1. Both rational charts and the strict density extension -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
noncomputable section
open Applications

variable {p k n : ℕ}

structure Faces (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n) : Prop
    extends FixedFaces H r where
  larger : IsExposedConeFace (densityLogCone (profileGraph H r) : Set (Slots p → ℝ))
    (densityFlatFace H r)
  product : densityFlatFace H r = densityEntropyRayInverse ''
    ((entropyCone p : Set (Subsets p → ℝ)) ×ˢ Set.Ici (0 : ℝ))
  slice : densityZeroSection H r = densityEntropyRayInverse ''
    ((entropyCone p : Set (Subsets p → ℝ)) ×ˢ ({0} : Set ℝ))
  strict : densityZeroSection H r ⊂ densityFlatFace H r
  inverse : Function.LeftInverse densityEntropyRayForward
    (densityEntropyRayInverse (I := Fin p) (K := ℝ))
  rational_in : ∀ (x : Subsets p → ℚ) (a : ℚ),
    densityEntropyRayInverse ((fun i => (x i : ℝ)), (a : ℝ)) =
      fun j => (densityEntropyRayInverse (K := ℚ) (x,a) j : ℝ)
  rational_out : ∀ y : Slots p → ℚ, densityEntropyRayForward (fun j => (y j : ℝ)) =
    ((fun i => ((densityEntropyRayForward (K := ℚ) y).1 i : ℝ)),
      ((densityEntropyRayForward (K := ℚ) y).2 : ℝ))

theorem two_faces (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin p × Fin k) ↪ Fin n), Faces H r := by
  obtain ⟨n,H,r,hc,ho,hs,hR,hprod,hD,hre,hbig,hde,hl,hi⟩ :=
    simultaneous_full_entropy_faces_verified p k hp hk
  rw [← entropyCone_eq p] at hR hprod hD
  have strict : densityZeroSection H r ⊂ densityFlatFace H r := by
    rw [hD,hprod]
    constructor
    · rintro _ ⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩
      exact ⟨(x,a),⟨hx,le_of_eq (show a = 0 from ha).symm⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,he⟩ := h (Set.mem_image_of_mem densityEntropyRayInverse
        (show ((0 : Subsets p → ℝ),(1:ℝ)) ∈
          (entropyCone p : Set (Subsets p → ℝ)) ×ˢ Set.Ici (0 : ℝ) from
          ⟨(entropyCone p).zero_mem,(show (0:ℝ) ≤ 1 from zero_le_one)⟩))
      have ha : z.2 = 0 := hz.2
      rw [hi.injective he] at ha
      exact one_ne_zero ha
  refine ⟨n,H,r,⟨⟨hc,ho,hs,hre,hde,?_,?_⟩,hbig,hprod,hD,strict,hi,
    densityEntropyRayInverse_ratCast,densityEntropyRayForward_ratCast⟩⟩
  · obtain ⟨P,hP⟩ := read_rational_map (profileQ (I := Fin p))
      (profileQ (K := ℚ)) profileQ_ratCast
    obtain ⟨B,hB⟩ := read_rational_map (countFaceInverse (I := Fin p))
      (countFaceInverse (K := ℚ)) countFaceInverse_ratCast
    exact ⟨P,B,by rw [hB,hR], by rw [hP,hB]; exact hl⟩
  · obtain ⟨P,hP⟩ := read_rational_map (densityEntropyForward (I := Fin p))
      _ densityEntropyForward_ratCast
    obtain ⟨B,hB⟩ := read_rational_map (densityEntropyInverse (I := Fin p))
      _ densityEntropyInverse_ratCast
    refine ⟨P,B,?_,?_⟩
    · rw [hB,hD]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(x,0),⟨hx,rfl⟩,densityEntropyRayInverse_zero x⟩
      rintro ⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩
      exact ⟨x,hx,by rw [show a = 0 from ha, densityEntropyRayInverse_zero]⟩
    · rw [hP,hB]
      exact densityEntropyForward_inverse

variable {I J : Type} [Fintype I] [Fintype J] {C : Set (I → ℝ)} {F S : Set (J → ℝ)}

theorem substitution (e : Chart C F) : readQ e.includeRows ⁻¹' F = C := by
  ext x
  change readQ e.includeRows x ∈ F ↔ x ∈ C
  exact ⟨fun hx => by
    obtain ⟨y,hy,he⟩ := e.image.symm.subset hx
    exact e.left.injective he ▸ hy,
    fun hx => e.image.subset (Set.mem_image_of_mem _ hx)⟩

theorem supporting_test (e : Chart C F) (h : IsExposedConeFace S F) :
    ∃ L : (J → ℝ) →L[ℝ] ℝ, (∀ z ∈ S, 0 ≤ L z) ∧
      ∀ x, x ∈ C ↔ readQ e.includeRows x ∈ S ∧ L (readQ e.includeRows x) = 0 := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨L,hL,fun x => ?_⟩
  exact Set.ext_iff.mp ((substitution e).symm.trans (congrArg (Set.preimage _) he)) x

def rows (M : J → I → ℚ) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := readQ M
  map_add' x y := by ext j; simp [readQ,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [readQ,Finset.mul_sum,mul_left_comm]

theorem polyhedral_transfer (e : Chart C F) (h : IsExposedConeFace S F)
    (hs : IsPolyhedralCone S) : IsPolyhedralCone C := by
  have hh : IsPolyhedralCone (readQ e.includeRows ⁻¹' F) :=
    (h.isPolyhedral hs).preimage (rows e.includeRows).toContinuousLinearMap
  rwa [substitution e] at hh

theorem nonpolyhedral {H : SimpleGraph (Fin n)} {r : (Fin 4 × Fin k) ↪ Fin n}
    (h : Faces H r) :
    ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) ∧
    ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) := by
  have hn : ¬ IsPolyhedralCone (entropyCone 4 : Set (Subsets 4 → ℝ)) := by
    rw [entropyCone_eq]
    exact almostEntropicFourNonpolyhedral
  exact ⟨fun hs => hn (polyhedral_transfer h.countChart.some h.raw hs),
    fun hs => hn (polyhedral_transfer h.densityChart.some h.density hs)⟩

theorem nonpolyhedral_pair (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin 4 × Fin k) ↪ Fin n), Faces H r ∧
      ¬ IsPolyhedralCone (countLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) ∧
      ¬ IsPolyhedralCone (densityLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) := by
  obtain ⟨n,H,r,h⟩ := two_faces 4 k (by decide) hk
  exact ⟨n,H,r,h,nonpolyhedral h⟩

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
