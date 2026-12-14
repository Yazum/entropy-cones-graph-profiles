import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaceIsomorphisms

/-! # Rational coordinates of the full density entropy cone and its ray -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I K : Type} [Fintype I] [CommRing K]

theorem densityFaceInverse_split (x : NonemptySubset I → K) (a : K) :
    densityFaceInverse (x, a) = densityZeroInverse x + a • flatProfile (1, (0 : NonemptySubset I → K)) := by
  rw [densityFaceInverse_apply, densityZeroInverse_apply, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

def densityEntropyRayInverse : ((NonemptySubset I → K) × K) →ₗ[K] (ProfileIndex I → K) :=
  densityFaceInverse.comp
    ((nonemptyEntropyRelativeEquiv.toLinearMap.comp (LinearMap.fst K _ _)).prod
      (LinearMap.snd K _ _))

def densityEntropyRayForward : (ProfileIndex I → K) →ₗ[K] ((NonemptySubset I → K) × K) :=
  (nonemptyEntropyRelativeEquiv.toLinearMap.comp profileQ).prod profileEll

@[simp] theorem densityEntropyRayInverse_apply (z : (NonemptySubset I → K) × K) :
    densityEntropyRayInverse z = densityFaceInverse (nonemptyEntropyRelativeEquiv z.1, z.2) := rfl

@[simp] theorem densityEntropyRayForward_apply (y : ProfileIndex I → K) :
    densityEntropyRayForward y = (nonemptyEntropyRelativeEquiv (profileQ y), profileEll y) := rfl

@[simp] theorem densityEntropyRayForward_inverse (z : (NonemptySubset I → ℝ) × ℝ) :
    densityEntropyRayForward (densityEntropyRayInverse z) = z := by
  change (nonemptyEntropyRelativeRealEquiv (profileQ
    (densityFaceInverse (nonemptyEntropyRelativeRealEquiv z.1, z.2))),
      profileEll (densityFaceInverse (nonemptyEntropyRelativeRealEquiv z.1, z.2))) = z
  have hh := densityFaceForward_inverse (nonemptyEntropyRelativeRealEquiv z.1, z.2)
  apply Prod.ext
  · have hq := congrArg Prod.fst hh
    change profileQ (densityFaceInverse (nonemptyEntropyRelativeRealEquiv z.1, z.2)) =
      nonemptyEntropyRelativeRealEquiv z.1 at hq
    rw [hq, nonemptyEntropyRelative_involutive]
  · have hs := congrArg (fun q : (NonemptySubset I → ℝ) × ℝ => q.2) hh
    exact hs

theorem densityEntropyRayInverse_injective :
    Function.Injective (densityEntropyRayInverse (I := I) (K := ℝ)) := by
  intro x y h
  simpa only [densityEntropyRayForward_inverse] using congrArg densityEntropyRayForward h

/-- A genuine linear equivalence onto the image subspace, with explicit inverse. -/
def densityEntropyRayEquiv : ((NonemptySubset I → ℝ) × ℝ) ≃ₗ[ℝ]
    LinearMap.range (densityEntropyRayInverse (I := I) (K := ℝ)) :=
  LinearEquiv.ofInjective _ densityEntropyRayInverse_injective

theorem densityEntropyRayInverse_forward_of_flat (y : ProfileIndex I → ℝ)
    (hy : flatProfile (profileBase y, profileQ y) = y) :
    densityEntropyRayInverse (densityEntropyRayForward y) = y := by
  change densityFaceInverse (nonemptyEntropyRelativeRealEquiv
    (nonemptyEntropyRelativeRealEquiv (profileQ y)), profileEll y) = y
  rw [nonemptyEntropyRelative_involutive]
  exact densityFaceInverse_forward_of_flat y hy

@[simp] theorem profileEll_densityEntropyRayInverse (z : (NonemptySubset I → ℝ) × ℝ) :
    profileEll (densityEntropyRayInverse z) = z.2 := by
  exact congrArg Prod.snd (densityFaceForward_inverse (nonemptyEntropyRelativeRealEquiv z.1, z.2))

@[simp] theorem densityEntropyRayInverse_zero (x : NonemptySubset I → ℝ) :
    densityEntropyRayInverse (x, 0) = densityEntropyInverse x := by
  change densityFaceInverse (nonemptyEntropyRelativeRealEquiv x, 0) =
    densityZeroInverse (nonemptyEntropyRelativeRealEquiv x)
  simp only [densityFaceInverse_apply, densityZeroInverse_apply, add_zero]

theorem profileEll_eq_base_sub_theta (y : ProfileIndex I → K) :
    profileEll y = profileBase y - nonemptyTheta (profileQ y) := by
  simp only [profileEll_apply, nonemptyTheta_apply, profileQExtended_apply]

theorem profileEll_ratCast (y : ProfileIndex I → ℚ) :
    profileEll (fun a => (y a : ℝ)) = (profileEll (K := ℚ) y : ℝ) := by
  rw [profileEll_eq_base_sub_theta, profileQ_ratCast, nonemptyTheta_ratCast,
    profileEll_eq_base_sub_theta, Rat.cast_sub]
  rfl

theorem densityEntropyRayInverse_ratCast (x : NonemptySubset I → ℚ) (a : ℚ) :
    densityEntropyRayInverse ((fun A => (x A : ℝ)), (a : ℝ)) =
      fun i => (densityEntropyRayInverse (K := ℚ) (x, a) i : ℝ) := by
  change densityFaceInverse (nonemptyEntropyRelativeRealEquiv (fun A => (x A : ℝ)), (a : ℝ)) = _
  rw [nonemptyEntropyRelative_ratCast, densityFaceInverse_ratCast]
  rfl

theorem densityEntropyRayForward_ratCast (y : ProfileIndex I → ℚ) :
    densityEntropyRayForward (fun a => (y a : ℝ)) =
      ((fun A => ((densityEntropyRayForward (K := ℚ) y).1 A : ℝ)),
        ((densityEntropyRayForward (K := ℚ) y).2 : ℝ)) := by
  apply Prod.ext
  · change nonemptyEntropyRelativeRealEquiv (profileQ (fun a => (y a : ℝ))) = _
    rw [profileQ_ratCast, nonemptyEntropyRelative_ratCast]
    rfl
  · exact profileEll_ratCast y

end

#print axioms densityEntropyRayEquiv
#print axioms densityEntropyRayForward_inverse
#print axioms densityEntropyRayInverse_ratCast
#print axioms densityEntropyRayForward_ratCast

end EntropyConesInGraphHomomorphismProfiles


