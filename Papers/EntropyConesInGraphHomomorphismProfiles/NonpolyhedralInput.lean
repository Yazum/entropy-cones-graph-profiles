import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyConeIsomorphism
import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralGeometry

/-! # The precise four-variable external nonpolyhedrality interface

The approved Matúš/Chan--Grant premise is stated on the 15 nonempty-subset
coordinates. Equivalence with the normalized full-coordinate representation
and transfer through the locally proved involution are verified here.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} [Fintype I]

def extendNonemptyLinear : (NonemptySubset I → ℝ) →ₗ[ℝ] (Finset I → ℝ) :=
  (normalizedEntropySpace (I := I) (K := ℝ)).subtype.comp
    nonemptyCoordinatesEquiv.symm.toLinearMap

def restrictNonemptyLinear : (Finset I → ℝ) →ₗ[ℝ] (NonemptySubset I → ℝ) :=
  LinearMap.pi fun A => LinearMap.proj A.1

def extendNonemptyContinuous : (NonemptySubset I → ℝ) →L[ℝ] (Finset I → ℝ) :=
  extendNonemptyLinear.toContinuousLinearMap

def restrictNonemptyContinuous : (Finset I → ℝ) →L[ℝ] (NonemptySubset I → ℝ) :=
  restrictNonemptyLinear.toContinuousLinearMap

omit [Fintype I] in
@[simp] theorem extendNonemptyLinear_apply (x : NonemptySubset I → ℝ) :
    extendNonemptyLinear x = extendNonemptyCoordinates x := rfl

omit [Fintype I] in
@[simp] theorem restrictNonemptyLinear_apply (h : Finset I → ℝ) (A : NonemptySubset I) :
    restrictNonemptyLinear h A = h A.1 := rfl

omit [Fintype I] in
theorem extend_restrict_normalized (h : Finset I → ℝ) (hzero : h ∅ = 0) :
    extendNonemptyLinear (restrictNonemptyLinear h) = h := by
  funext A
  by_cases hA : A.Nonempty
  · simp [extendNonemptyCoordinates, hA]
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using hzero.symm

def nonemptyAlmostEntropicCone : Set (NonemptySubset I → ℝ) :=
  extendNonemptyContinuous ⁻¹' (almostEntropicCone I : Set (Finset I → ℝ))

theorem mem_almostEntropic_iff_nonempty (h : Finset I → ℝ) :
    h ∈ almostEntropicCone I ↔
      h ∅ = 0 ∧ restrictNonemptyContinuous h ∈ nonemptyAlmostEntropicCone := by
  constructor
  · intro hh
    refine ⟨almostEntropic_empty hh, ?_⟩
    change extendNonemptyLinear (restrictNonemptyLinear h) ∈ almostEntropicCone I
    rwa [extend_restrict_normalized h (almostEntropic_empty hh)]
  · rintro ⟨hz, hh⟩
    change extendNonemptyLinear (restrictNonemptyLinear h) ∈ almostEntropicCone I at hh
    rwa [extend_restrict_normalized h hz] at hh

theorem polyhedral_almostEntropic_iff :
    IsPolyhedralCone (almostEntropicCone I : Set (Finset I → ℝ)) ↔
      IsPolyhedralCone (nonemptyAlmostEntropicCone (I := I)) := by
  constructor
  · intro hh
    exact hh.preimage extendNonemptyContinuous
  · intro hh
    have he : (almostEntropicCone I : Set (Finset I → ℝ)) =
        {h | h ∅ = 0} ∩ restrictNonemptyContinuous ⁻¹' nonemptyAlmostEntropicCone := by
      ext h
      exact mem_almostEntropic_iff_nonempty h
    rw [he]
    exact (isPolyhedralCone_zero_set (ContinuousLinearMap.proj ∅)).inter
      (hh.preimage restrictNonemptyContinuous)

/-- The second approved external theorem, on precisely 15 real coordinates.
This definition introduces a proposition to be supplied as a theorem argument,
not a custom axiom or an opaque unproved fact. -/
def AlmostEntropicFourNonpolyhedral : Prop :=
  ¬ IsPolyhedralCone (nonemptyAlmostEntropicCone (I := Fin 4))

theorem almostEntropicFour_nonpolyhedral (hNP : AlmostEntropicFourNonpolyhedral) :
    ¬ IsPolyhedralCone (almostEntropicCone (Fin 4) : Set (Finset (Fin 4) → ℝ)) :=
  fun hh => hNP (polyhedral_almostEntropic_iff.mp hh)

theorem preimage_relativeEntropyCone (hMC : TightPartPreservesAlmostEntropic I) :
    (entropyRelativeContinuous (I := I)) ⁻¹' relativeEntropyCone =
      (almostEntropicCone I : Set (Finset I → ℝ)) := by
  ext h
  change entropyRelativeMap h ∈ relativeEntropyCone ↔ h ∈ almostEntropicCone I
  rw [mem_relativeEntropyCone_iff hMC, entropyRelative_involutive h]

theorem relativeEntropyFour_nonpolyhedral
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral) :
    ¬ IsPolyhedralCone (relativeEntropyCone (I := Fin 4)) := by
  intro hD
  apply almostEntropicFour_nonpolyhedral hNP
  rw [← preimage_relativeEntropyCone (hMC 4 (by decide))]
  exact hD.preimage entropyRelativeContinuous

end

#print axioms polyhedral_almostEntropic_iff
#print axioms relativeEntropyFour_nonpolyhedral

end EntropyConesInGraphHomomorphismProfiles

