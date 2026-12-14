import Papers.EntropyConesInGraphHomomorphismProfiles.GraphDensityConstraint
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphConeUpperFaces

/-! # Explicit linear face parametrizations

All formulas are defined over an arbitrary commutative ring. The count face,
density zero section, and density face with its extra coordinate have explicit
left inverses before imposing entropy-cone membership.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I K : Type*} [Fintype I] [CommRing K]

def nonemptyExtensionLinear : (NonemptySubset I → K) →ₗ[K] (Finset I → K) :=
  (normalizedEntropySpace (I := I) (K := K)).subtype.comp nonemptyCoordinatesEquiv.symm.toLinearMap

def nonemptyTheta : (NonemptySubset I → K) →ₗ[K] K :=
  (∑ i : I, (LinearMap.proj i).comp lastIncrementMap).comp nonemptyExtensionLinear

def countFaceInverse : (NonemptySubset I → K) →ₗ[K] (ProfileIndex I → K) :=
  flatProfile.comp (((LinearMap.proj Finset.univ).comp nonemptyExtensionLinear).prod (LinearMap.id))

def densityZeroInverse : (NonemptySubset I → K) →ₗ[K] (ProfileIndex I → K) :=
  flatProfile.comp (nonemptyTheta.prod (LinearMap.id))

def densityFaceInverse : ((NonemptySubset I → K) × K) →ₗ[K] (ProfileIndex I → K) :=
  flatProfile.comp (((nonemptyTheta.comp (LinearMap.fst K _ _)) +
    LinearMap.snd K _ _).prod (LinearMap.fst K _ _))

def densityFaceForward : (ProfileIndex I → K) →ₗ[K] ((NonemptySubset I → K) × K) :=
  profileQ.prod profileEll

omit [Fintype I] in
@[simp] theorem nonemptyExtensionLinear_apply (x : NonemptySubset I → K) :
    nonemptyExtensionLinear x = extendNonemptyCoordinates x := rfl

@[simp] theorem nonemptyTheta_apply (x : NonemptySubset I → K) :
    nonemptyTheta x = ∑ i, (extendNonemptyCoordinates x Finset.univ -
      extendNonemptyCoordinates x (Finset.univ.erase i)) := by
  simp [nonemptyTheta, lastIncrementMap]

@[simp] theorem countFaceInverse_apply (x : NonemptySubset I → K) :
    countFaceInverse x = flatProfile (extendNonemptyCoordinates x Finset.univ, x) := rfl

@[simp] theorem densityZeroInverse_apply (x : NonemptySubset I → K) :
    densityZeroInverse x = flatProfile (nonemptyTheta x, x) := rfl

@[simp] theorem densityFaceInverse_apply (z : (NonemptySubset I → K) × K) :
    densityFaceInverse z = flatProfile (nonemptyTheta z.1 + z.2, z.1) := rfl

@[simp] theorem profileEll_flat (z : K × (NonemptySubset I → K)) :
    profileEll (flatProfile z) = z.1 - nonemptyTheta z.2 := by
  simp [profileEll_apply, profileQExtended_apply, nonemptyTheta_apply]

@[simp] theorem profileQ_countFaceInverse (x : NonemptySubset I → K) :
    profileQ (countFaceInverse x) = x := by simp

@[simp] theorem profileQ_densityZeroInverse (x : NonemptySubset I → K) :
    profileQ (densityZeroInverse x) = x := by simp

@[simp] theorem densityFaceForward_inverse (z : (NonemptySubset I → K) × K) :
    densityFaceForward (densityFaceInverse z) = z := by
  apply Prod.ext
  · change profileQ (densityFaceInverse z) = z.1
    simp
  · change profileEll (densityFaceInverse z) = z.2
    simp

theorem countFaceInverse_injective :
    Function.Injective (countFaceInverse : (NonemptySubset I → K) → (ProfileIndex I → K)) := by
  intro x y h
  simpa using congrArg profileQ h

theorem densityZeroInverse_injective :
    Function.Injective (densityZeroInverse : (NonemptySubset I → K) → (ProfileIndex I → K)) := by
  intro x y h
  simpa using congrArg profileQ h

theorem densityFaceInverse_injective :
    Function.Injective (densityFaceInverse :
      ((NonemptySubset I → K) × K) → (ProfileIndex I → K)) := by
  intro x y h
  simpa only [densityFaceForward_inverse] using congrArg densityFaceForward h

omit [Fintype I] in
theorem nonemptyExtension_ratCast (x : NonemptySubset I → ℚ) :
    extendNonemptyCoordinates (fun A => (x A : ℝ)) =
      fun A => (extendNonemptyCoordinates x A : ℝ) := by
  funext A
  by_cases hA : A.Nonempty <;> simp [extendNonemptyCoordinates, hA]

theorem flatProfile_ratCast (d : ℚ) (x : NonemptySubset I → ℚ) :
    flatProfile ((d : ℝ), fun A => (x A : ℝ)) =
      fun a => (flatProfile (K := ℚ) (d, x) a : ℝ) := by
  funext a
  rcases a with u | (A | j)
  · rfl
  · change 2 * (d : ℝ) - (x A : ℝ) = ((2 * d - x A : ℚ) : ℝ)
    norm_cast
  · change (1 + ((j.1 + 1 : ℕ) : ℝ) * Fintype.card (NonemptySubset I)) * (d : ℝ) -
        ((j.1 + 1 : ℕ) : ℝ) * ∑ A, (x A : ℝ) =
      (((1 + ((j.1 + 1 : ℕ) : ℚ) * Fintype.card (NonemptySubset I)) * d -
        ((j.1 + 1 : ℕ) : ℚ) * ∑ A, x A : ℚ) : ℝ)
    norm_cast

theorem nonemptyTheta_ratCast (x : NonemptySubset I → ℚ) :
    nonemptyTheta (fun A => (x A : ℝ)) = (nonemptyTheta (K := ℚ) x : ℝ) := by
  simp only [nonemptyTheta_apply, nonemptyExtension_ratCast]
  norm_cast

theorem countFaceInverse_ratCast (x : NonemptySubset I → ℚ) :
    countFaceInverse (fun A => (x A : ℝ)) = fun a => (countFaceInverse (K := ℚ) x a : ℝ) := by
  simp only [countFaceInverse_apply, nonemptyExtension_ratCast]
  exact flatProfile_ratCast _ x

theorem densityZeroInverse_ratCast (x : NonemptySubset I → ℚ) :
    densityZeroInverse (fun A => (x A : ℝ)) = fun a => (densityZeroInverse (K := ℚ) x a : ℝ) := by
  simp only [densityZeroInverse_apply, nonemptyTheta_ratCast]
  exact flatProfile_ratCast _ x

theorem densityFaceInverse_ratCast (x : NonemptySubset I → ℚ) (a : ℚ) :
    densityFaceInverse ((fun A => (x A : ℝ)), (a : ℝ)) =
      fun i => (densityFaceInverse (K := ℚ) (x, a) i : ℝ) := by
  simp only [densityFaceInverse_apply, nonemptyTheta_ratCast, ← Rat.cast_add]
  exact flatProfile_ratCast _ x

end

#print axioms densityFaceForward_inverse
#print axioms countFaceInverse_ratCast
#print axioms densityFaceInverse_ratCast

end EntropyConesInGraphHomomorphismProfiles

