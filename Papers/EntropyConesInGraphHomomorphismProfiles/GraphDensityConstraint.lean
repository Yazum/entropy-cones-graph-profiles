import Papers.EntropyConesInGraphHomomorphismProfiles.GraphConditionalIndependence
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphCommonEvent

/-! # The density extra ray as a nonnegative linear graph-profile penalty -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

section LinearCoordinates

variable {I K : Type*} [Fintype I] [CommRing K]

/-- The q-coordinates, with the empty-set coordinate fixed to zero. -/
def profileQExtended : (ProfileIndex I → K) →ₗ[K] (Finset I → K) :=
  ((normalizedEntropySpace (I := I) (K := K)).subtype.comp
    nonemptyCoordinatesEquiv.symm.toLinearMap).comp profileQ

omit [Fintype I] in
@[simp] theorem profileQExtended_apply (y : ProfileIndex I → K) (A : Finset I) :
    profileQExtended y A = extendNonemptyCoordinates (profileQ y) A := rfl

/-- The manuscript's ℓ = d - ∑ᵢ(q_N - q_{N\{i}}). -/
def profileEll : (ProfileIndex I → K) →ₗ[K] K :=
  profileBase - ∑ i : I, (LinearMap.proj i).comp (lastIncrementMap.comp profileQExtended)

@[simp] theorem profileEll_apply (y : ProfileIndex I → K) :
    profileEll y = profileBase y -
      ∑ i, (profileQExtended y Finset.univ - profileQExtended y (Finset.univ.erase i)) := by
  simp [profileEll]

end LinearCoordinates

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

omit [Fintype I] in
theorem uniformLawLogCollision_homRootVariables (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : Finset I) :
    uniformLawLogCollision (homRootVariables H G r) A =
      Real.log (TemplateGluing.rootCollision H G (rootGroupSet r A)) := by
  unfold uniformLawLogCollision marginalLogSecondMoment
  rw [marginalSecondMoment_homRootVariables_count]

omit [Fintype I] in
theorem uniformLawFactors_homRootVariables (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) :
    uniformLawFactors (homRootVariables H G r) =
      fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1) := by
  funext A f
  exact marginalFactor_homRootVariables_count H G r A f

omit [Fintype I] in
theorem profileQExtended_densityLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) (A : Finset I) :
    profileQExtended (densityLogVector (profileGraph H r) G) A =
      (k : ℝ) * (A.card : ℝ) * Real.log (Fintype.card W : ℝ) +
        uniformLawLogCollision (homRootVariables H G r) A := by
  rw [profileQExtended_apply]
  by_cases hA : A.Nonempty
  · rw [extendNonemptyCoordinates, dif_pos hA, profileQ_densityLogVector H r G hM]
    rw [TemplateGluing.rootSecondMoment_eq,
      Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (TemplateGluing.rootCollision_pos H G _ hM).ne', Real.log_pow,
      card_rootGroupSet, Nat.cast_mul, uniformLawLogCollision_homRootVariables]
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
    have hc : uniformLawLogCollision (homRootVariables H G r) ∅ = 0 :=
      marginalLogSecondMoment_empty (uniformFiniteWeight (H →g G)) uniformFiniteWeight_sum
        (homRootVariables H G r) (fun _ _ => 1)
    simp [hc]

theorem card_nonroots (r : (I × Fin k) ↪ V) :
    Fintype.card {v : V // v ∉ Set.range r} + k * Fintype.card I = Fintype.card V := by
  have hcard : Fintype.card (Set.range r) = k * Fintype.card I := by
    rw [← Fintype.card_congr (Equiv.ofInjective r r.injective)]
    simp [Nat.mul_comm]
  have hle : Fintype.card (Set.range r) ≤ Fintype.card V := Fintype.card_subtype_le _
  rw [Fintype.card_subtype_compl, ← hcard]
  exact Nat.sub_add_cancel hle

theorem profileEll_densityLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) :
    profileEll (densityLogVector (profileGraph H r) G) =
      uniformLawDensityExcess (homRootVariables H G r) (homNonrootVariables H G r) := by
  have hlog : -Real.log (homDensity H G) =
      (Fintype.card V : ℝ) * Real.log (Fintype.card W : ℝ) - Real.log (Fintype.card (H →g G) : ℝ) := by
    unfold homDensity
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, homCount_eq_card,
      Real.log_div (Nat.cast_ne_zero.mpr (homCount_eq_card H G ▸ hM.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), Real.log_pow]
    ring
  have hsum :
      (∑ i : I, ((k : ℝ) * ((Finset.univ : Finset I).card : ℝ) * Real.log (Fintype.card W : ℝ) +
          uniformLawLogCollision (homRootVariables H G r) Finset.univ -
        ((k : ℝ) * ((Finset.univ.erase i).card : ℝ) * Real.log (Fintype.card W : ℝ) +
          uniformLawLogCollision (homRootVariables H G r) (Finset.univ.erase i)))) =
      (k : ℝ) * (Fintype.card I : ℝ) * Real.log (Fintype.card W : ℝ) +
        ∑ i, (uniformLawLogCollision (homRootVariables H G r) Finset.univ -
          uniformLawLogCollision (homRootVariables H G r) (Finset.univ.erase i)) := by
    calc
      _ = ∑ i : I, ((k : ℝ) * Real.log (Fintype.card W : ℝ) +
          (uniformLawLogCollision (homRootVariables H G r) Finset.univ -
            uniformLawLogCollision (homRootVariables H G r) (Finset.univ.erase i))) := by
        apply Finset.sum_congr rfl
        intro i _
        have hc : ((Finset.univ : Finset I).card : ℝ) = ((Finset.univ.erase i).card : ℝ) + 1 := by
          exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ i)).symm
        rw [hc]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  rw [profileEll_apply, profileBase_densityLogVector, hlog]
  simp_rw [profileQExtended_densityLogVector H r G hM]
  rw [hsum]
  unfold uniformLawDensityExcess
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  have hc : (Fintype.card {v : V // v ∉ Set.range r} : ℝ) +
      (k : ℝ) * (Fintype.card I : ℝ) = Fintype.card V := by
    exact_mod_cast card_nonroots r
  rw [← hc]
  ring

/-- Source equation `eq:ellpenalty`, now on the actual logarithmic graph
profile. This uses a proved conditional law and actual powers to remove constants. -/
theorem densityProfile_ellPenalty_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G)
    (hI : 0 < Fintype.card I) (hroot : H.IsIndepSet (Set.range r)) :
    0 ≤ profileEll (densityLogVector (profileGraph H r) G) +
      (Fintype.card I : ℝ) * densityProfileU (densityLogVector (profileGraph H r) G) +
      (3 * (Fintype.card I : ℝ) / 2) * densityProfileV (densityLogVector (profileGraph H r) G) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  rw [profileEll_densityLogVector H r G hM,
    (densityProfile_penalties_eq H r G hM).1, (densityProfile_penalties_eq H r G hM).2]
  simpa only [uniformLawFactors_homRootVariables] using
    homRootVariables_densityExcess_nonneg H G r hroot hI

#print axioms profileEll_densityLogVector
#print axioms densityProfile_ellPenalty_nonneg

end

end EntropyConesInGraphHomomorphismProfiles
