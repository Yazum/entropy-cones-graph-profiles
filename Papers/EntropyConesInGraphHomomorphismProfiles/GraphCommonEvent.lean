import Papers.EntropyConesInGraphHomomorphismProfiles.ProfilePenalties

/-! # Common-event bounds for actual graph profiles

The witnesses are obtained from the uniform law on actual homomorphisms.
The count reference is identically one; the density reference is the uniform
law on all k-tuples of host vertices. Zero counts are never logged.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

omit [Fintype I] in
theorem marginalSecondMoment_homRootVariables_count (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : Finset I) :
    relativeSecondMoment
      (marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A)
      (productReference (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) A) =
      TemplateGluing.rootCollision H G (rootGroupSet r A) := by
  have hp : marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A =
      fun y => TemplateGluing.rootProbability H G (rootGroupSet r A)
        ((rootValuesEquiv r A).symm y) :=
    funext (marginalWeight_homRootVariables H G r A)
  have hr : productReference (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) A = fun _ => 1 := by
    funext y
    simp only [productReference, Finset.prod_const_one]
  rw [hp, hr]
  have he := relativeSecondMoment_equiv (rootValuesEquiv r A).symm
    (TemplateGluing.rootProbability H G (rootGroupSet r A)) (fun _ => (1 : ℝ))
  simpa only [relativeSecondMoment, div_one, TemplateGluing.rootCollision] using he

omit [Fintype I] in
theorem marginalFactor_homRootVariables_count (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : NonemptySubset I) (f : H →g G) :
    marginalObservationFactor (uniformFiniteWeight (H →g G)) (homRootVariables H G r)
      (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) A f =
      TemplateGluing.rootFactor H G (rootGroupSet r A.1) f := by
  change marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A.1
      (restrictObservation (homRootVariables H G r) A.1 f) /
    (productReference (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) A.1
      (restrictObservation (homRootVariables H G r) A.1 f) *
      relativeSecondMoment
        (marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A.1)
        (productReference (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) A.1)) = _
  rw [marginalWeight_homRootVariables H G r A.1,
    marginalSecondMoment_homRootVariables_count H G r A.1]
  have he : (rootValuesEquiv r A.1).symm (restrictObservation (homRootVariables H G r) A.1 f) =
      TemplateGluing.rootObservation H G (rootGroupSet r A.1) f := by
    change (rootValuesEquiv r A.1).symm
      ((rootValuesEquiv r A.1) (TemplateGluing.rootObservation H G (rootGroupSet r A.1) f)) = _
    exact Equiv.symm_apply_apply _ _
  rw [he]
  simp only [productReference, Finset.prod_const_one, one_mul, TemplateGluing.rootFactor]

theorem densityProfile_common_bounds (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V) (G : SimpleGraph W) [Nonempty W]
    (hM : 0 < homCount H G) (hI : 0 < Fintype.card I) :
    ∃ d ∈ relativeEntropyCone (I := I), ∀ A : NonemptySubset I,
      profileQ (densityLogVector (profileGraph H r) G) A -
        densityProfileU (densityLogVector (profileGraph H r) G) ≤ d A.1 ∧
      d A.1 ≤ profileQ (densityLogVector (profileGraph H r) G) A +
        densityProfileV (densityLogVector (profileGraph H r) G) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  have hfac : marginalObservationFactor (uniformFiniteWeight (H →g G))
      (homRootVariables H G r) (fun _ : I => uniformFiniteWeight (Fin k → W)) =
      fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1) := by
    funext A f
    exact marginalFactor_homRootVariables H G r A f
  obtain ⟨d, hd, hb⟩ := common_relativeEntropyCone_bounds hMC
    (fun f : H →g G => (uniformFiniteWeight_pos f).le) uniformFiniteWeight_sum
    (homRootVariables H G r) (fun _ : I => uniformFiniteWeight (Fin k → W))
    (fun _ y => uniformFiniteWeight_pos y) (fun _ => uniformFiniteWeight_sum) hI
  refine ⟨d, hd, fun A => ?_⟩
  rw [profileQ_densityLogVector H r G hM,
    (densityProfile_penalties_eq H r G hM).1, (densityProfile_penalties_eq H r G hM).2]
  have hh := hb A
  simpa only [marginalLogSecondMoment, marginalSecondMoment_homRootVariables,
    hfac] using hh

theorem countProfile_common_bounds (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) (hI : 0 < Fintype.card I) :
    ∃ h ∈ almostEntropicCone I, ∀ A : NonemptySubset I,
      profileQ (countLogVector (profileGraph H r) G) A -
        countProfileV (countLogVector (profileGraph H r) G) ≤ h A.1 ∧
      h A.1 ≤ profileQ (countLogVector (profileGraph H r) G) A +
        countProfileU (countLogVector (profileGraph H r) G) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  have hfac : marginalObservationFactor (uniformFiniteWeight (H →g G))
      (homRootVariables H G r) (fun _ : I => fun _ : Fin k → W => (1 : ℝ)) =
      fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1) := by
    funext A f
    exact marginalFactor_homRootVariables_count H G r A f
  obtain ⟨h, hh, hb⟩ := common_almostEntropicCone_bounds
    (fun f : H →g G => (uniformFiniteWeight_pos f).le) uniformFiniteWeight_sum
    (homRootVariables H G r) hI
  refine ⟨h, hh, fun A => ?_⟩
  rw [profileQ_countLogVector H r G hM,
    (countProfile_penalties_eq H r G hM).1, (countProfile_penalties_eq H r G hM).2]
  have ht := hb A
  simpa only [marginalLogSecondMoment, marginalSecondMoment_homRootVariables_count,
    hfac] using ht

end

#print axioms densityProfile_common_bounds
#print axioms countProfile_common_bounds

end EntropyConesInGraphHomomorphismProfiles

