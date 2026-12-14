import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaces

/-! # Rational linear isomorphisms with the original almost-entropic cone -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def nonemptyEntropyRelativeRealEquiv :
    (NonemptySubset I → ℝ) ≃ₗ[ℝ] (NonemptySubset I → ℝ) :=
  nonemptyEntropyRelativeEquiv

@[simp] theorem nonemptyEntropyRelativeRealEquiv_apply (x : NonemptySubset I → ℝ) :
    nonemptyEntropyRelativeRealEquiv x =
      restrictNonemptyLinear (entropyRelativeMap (extendNonemptyLinear x)) := rfl

theorem extend_nonemptyEntropyRelative (x : NonemptySubset I → ℝ) :
    extendNonemptyLinear (nonemptyEntropyRelativeRealEquiv x) =
      entropyRelativeMap (extendNonemptyLinear x) := by
  rw [nonemptyEntropyRelativeRealEquiv_apply, extend_restrict_normalized]
  exact entropyRelative_preserves_normalization _ (extendNonemptyCoordinates_empty x)

@[simp] theorem nonemptyEntropyRelative_involutive (x : NonemptySubset I → ℝ) :
    nonemptyEntropyRelativeRealEquiv (nonemptyEntropyRelativeRealEquiv x) = x := by
  rw [nonemptyEntropyRelativeRealEquiv_apply, extend_nonemptyEntropyRelative,
    entropyRelative_involutive, restrict_extendNonempty]

theorem nonemptyEntropyRelative_mem_iff (hMC : TightPartPreservesAlmostEntropic I)
    (x : NonemptySubset I → ℝ) :
    nonemptyEntropyRelativeRealEquiv x ∈ nonemptyRelativeEntropyCone ↔
      x ∈ nonemptyAlmostEntropicCone := by
  change extendNonemptyLinear (nonemptyEntropyRelativeRealEquiv x) ∈ relativeEntropyCone ↔
    extendNonemptyLinear x ∈ almostEntropicCone I
  rw [extend_nonemptyEntropyRelative, mem_relativeEntropyCone_iff hMC, entropyRelative_involutive]

theorem nonemptyEntropyRelative_image (hMC : TightPartPreservesAlmostEntropic I) :
    nonemptyEntropyRelativeRealEquiv '' nonemptyAlmostEntropicCone =
      nonemptyRelativeEntropyCone (I := I) := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (nonemptyEntropyRelative_mem_iff hMC h).mpr hh
  · intro hx
    refine ⟨nonemptyEntropyRelativeRealEquiv x, ?_, nonemptyEntropyRelative_involutive x⟩
    apply (nonemptyEntropyRelative_mem_iff hMC _).mp
    simpa only [nonemptyEntropyRelative_involutive] using hx

def densityEntropyInverse : (NonemptySubset I → ℝ) →ₗ[ℝ] (ProfileIndex I → ℝ) :=
  densityZeroInverse.comp nonemptyEntropyRelativeRealEquiv.toLinearMap

def densityEntropyForward : (ProfileIndex I → ℝ) →ₗ[ℝ] (NonemptySubset I → ℝ) :=
  nonemptyEntropyRelativeRealEquiv.toLinearMap.comp profileQ

@[simp] theorem densityEntropyForward_inverse (x : NonemptySubset I → ℝ) :
    densityEntropyForward (densityEntropyInverse x) = x := by
  change nonemptyEntropyRelativeRealEquiv
    (profileQ (densityZeroInverse (nonemptyEntropyRelativeRealEquiv x))) = x
  rw [profileQ_densityZeroInverse, nonemptyEntropyRelative_involutive]

theorem densityEntropyInverse_injective :
    Function.Injective (densityEntropyInverse : (NonemptySubset I → ℝ) → (ProfileIndex I → ℝ)) := by
  intro x y h
  simpa only [densityEntropyForward_inverse] using congrArg densityEntropyForward h

theorem densityEntropyFace_eq_image (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) :
    densityZeroSection H r = densityEntropyInverse '' nonemptyAlmostEntropicCone := by
  rw [densityZeroSection_eq_image hMC H hH r hk hI z hz hstar,
    ← nonemptyEntropyRelative_image hMC, Set.image_image]
  rfl

theorem nonemptyEntropyRelative_ratCast (x : NonemptySubset I → ℚ) :
    nonemptyEntropyRelativeRealEquiv (fun A => (x A : ℝ)) =
      fun A => (nonemptyEntropyRelativeEquiv (K := ℚ) x A : ℝ) := by
  change restrictNonemptyLinear
    (entropyRelativeMap (extendNonemptyCoordinates (fun A => (x A : ℝ)))) = _
  rw [nonemptyExtension_ratCast, entropyRelative_ratCast]
  rfl

theorem densityEntropyInverse_ratCast (x : NonemptySubset I → ℚ) :
    densityEntropyInverse (fun A => (x A : ℝ)) =
      fun a => (densityZeroInverse (K := ℚ) (nonemptyEntropyRelativeEquiv (K := ℚ) x) a : ℝ) := by
  change densityZeroInverse (nonemptyEntropyRelativeRealEquiv (fun A => (x A : ℝ))) = _
  rw [nonemptyEntropyRelative_ratCast, densityZeroInverse_ratCast]

omit [Fintype I] in
theorem profileQ_ratCast (y : ProfileIndex I → ℚ) :
    profileQ (fun a => (y a : ℝ)) = fun A => (profileQ (K := ℚ) y A : ℝ) := by
  funext A
  change 2 * (y (Sum.inl ()) : ℝ) - (y (Sum.inr (Sum.inl A)) : ℝ) =
    ((2 * y (Sum.inl ()) - y (Sum.inr (Sum.inl A)) : ℚ) : ℝ)
  norm_cast

theorem densityEntropyForward_ratCast (y : ProfileIndex I → ℚ) :
    densityEntropyForward (fun a => (y a : ℝ)) =
      fun A => (nonemptyEntropyRelativeEquiv (K := ℚ) (profileQ y) A : ℝ) := by
  change nonemptyEntropyRelativeRealEquiv (profileQ (fun a => (y a : ℝ))) = _
  rw [profileQ_ratCast, nonemptyEntropyRelative_ratCast]

end

#print axioms densityEntropyFace_eq_image
#print axioms densityEntropyForward_inverse
#print axioms densityEntropyInverse_ratCast
#print axioms densityEntropyForward_ratCast

end EntropyConesInGraphHomomorphismProfiles

