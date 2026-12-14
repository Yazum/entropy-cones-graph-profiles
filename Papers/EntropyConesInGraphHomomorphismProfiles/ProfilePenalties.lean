import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileMomentIdentities

/-! # Linear exposing penalties

The manuscript's Δ,U,V are linear in the graph log coordinates. Their
simultaneous zero set is exactly the two zero moment-log equations.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} {K : Type*} [Fintype I] [CommRing K]

def profileGap (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K) :
    (ProfileIndex I → K) →ₗ[K] K := b 1 - (2 : K) • b 0

def profileU (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K) :
    (ProfileIndex I → K) →ₗ[K] K :=
  ((Fintype.card (NonemptySubset I) : K) - 1) • profileGap b - b 0

def profileV (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K) :
    (ProfileIndex I → K) →ₗ[K] K := (2 : K) • profileGap b

abbrev densityProfileU : (ProfileIndex I → K) →ₗ[K] K := profileU profileMomentLogDensity
abbrev densityProfileV : (ProfileIndex I → K) →ₗ[K] K := profileV profileMomentLogDensity
abbrev countProfileU : (ProfileIndex I → K) →ₗ[K] K := profileU profileMomentLogCount
abbrev countProfileV : (ProfileIndex I → K) →ₗ[K] K := profileV profileMomentLogCount

omit [Fintype I] in
@[simp] theorem profileGap_apply (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K)
    (y : ProfileIndex I → K) : profileGap b y = b 1 y - 2 * b 0 y := rfl

@[simp] theorem profileU_apply (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K)
    (y : ProfileIndex I → K) :
    profileU b y = (Fintype.card (NonemptySubset I) - 1) * profileGap b y - b 0 y := rfl

omit [Fintype I] in
@[simp] theorem profileV_apply (b : Fin 2 → (ProfileIndex I → K) →ₗ[K] K)
    (y : ProfileIndex I → K) : profileV b y = 2 * profileGap b y := rfl

theorem profilePenalties_zero_iff (b : Fin 2 → (ProfileIndex I → ℝ) →ₗ[ℝ] ℝ)
    (y : ProfileIndex I → ℝ) :
    (profileU b y = 0 ∧ profileV b y = 0) ↔ ∀ j, b j y = 0 := by
  simp only [profileU_apply, profileV_apply, profileGap_apply]
  constructor
  · rintro ⟨hu, hv⟩ j
    have hg : b 1 y - 2 * b 0 y = 0 := by linarith
    have hb0 : b 0 y = 0 := by rw [hg] at hu; linarith
    fin_cases j
    · exact hb0
    · change b 1 y = 0
      linarith
  · intro h
    simp [h]

theorem densityProfile_flat_iff (y : ProfileIndex I → ℝ) :
    (densityProfileU y = 0 ∧ densityProfileV y = 0) ↔
      flatProfile (profileBase y, profileQ y) = y := by
  rw [profilePenalties_zero_iff]
  constructor
  · exact flatProfile_reconstruct y
  · intro hy j
    rw [← hy]
    exact profileMomentLogDensity_flat _ j

theorem countProfile_flat_iff (y : ProfileIndex I → ℝ) :
    (countProfileU y = 0 ∧ countProfileV y = 0) ↔
      flatProfile (profileBase y, profileQ y) = y := by
  rw [profilePenalties_zero_iff]
  constructor
  · intro hy
    apply flatProfile_reconstruct y
    intro j
    have hj := hy j
    simpa only [profileMomentLogCount, LinearMap.neg_apply, neg_eq_zero] using hj
  · intro hy j
    rw [← hy]
    exact profileMomentLogCount_flat _ j

namespace TemplateGluing

variable {V W J : Type*} [Fintype V] [Fintype W] [Fintype J]

theorem momentGap_rootFactors (H : SimpleGraph V) (G : SimpleGraph W) (S : J → Set V)
    (hM : 0 < homCount H G) :
    momentGap (uniformFiniteWeight (H →g G)) (fun i => rootFactor H G (S i)) =
      Real.log (rootCommonMoment H G S 2) - 2 * Real.log (rootCommonMoment H G S 1) := by
  have h1 := rootCommonMoment_pos H G S hM 1
  have h2 := rootCommonMoment_pos H G S hM 2
  simp only [rootCommonMoment, pow_one] at h1 h2
  unfold momentGap rootCommonMoment
  simp only [pow_one]
  rw [Real.log_div h2.ne' (pow_ne_zero _ h1.ne'), Real.log_pow]
  norm_num

theorem rootFactors_penalties_nonneg (H : SimpleGraph V) (G : SimpleGraph W)
    (S : J → Set V) (hM : 0 < homCount H G) (hJ : 0 < Fintype.card J) :
    0 ≤ momentPenaltyU (uniformFiniteWeight (H →g G)) (fun i => rootFactor H G (S i)) ∧
      0 ≤ momentPenaltyV (uniformFiniteWeight (H →g G)) (fun i => rootFactor H G (S i)) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  apply commonMoment_penalties_nonneg (fun f => (uniformFiniteWeight_pos f).le)
    uniformFiniteWeight_sum _ (fun i f => (rootFactor_pos H G (S i) hM f).le)
    (fun i => rootFactor_expectation H G (S i) hM) hJ
  simpa only [rootCommonMoment, pow_one] using rootCommonMoment_pos H G S hM 1

end TemplateGluing

variable {V W : Type} [Fintype V] [Fintype W] {k : ℕ}

theorem profilePenalties_eq_rootFactors (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G)
    (b : Fin 2 → (ProfileIndex I → ℝ) →ₗ[ℝ] ℝ) (y : ProfileIndex I → ℝ)
    (hb : ∀ j, b j y = Real.log (TemplateGluing.rootCommonMoment H G
      (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1))) :
    profileU b y =
        momentPenaltyU (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) ∧
    profileV b y =
        momentPenaltyV (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) := by
  simp only [profileU_apply, profileV_apply, profileGap_apply, hb, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.reduceAdd]
  rw [momentPenaltyU, momentPenaltyV, TemplateGluing.momentGap_rootFactors H G _ hM]
  simp only [TemplateGluing.rootCommonMoment, pow_one, and_self]

theorem densityProfile_penalties_eq (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) :
    densityProfileU (densityLogVector (profileGraph H r) G) =
        momentPenaltyU (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) ∧
    densityProfileV (densityLogVector (profileGraph H r) G) =
        momentPenaltyV (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) :=
  profilePenalties_eq_rootFactors H r G hM _ _
    (profileMomentLogDensity_densityLogVector H r G hM)

theorem countProfile_penalties_eq (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) :
    countProfileU (countLogVector (profileGraph H r) G) =
        momentPenaltyU (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) ∧
    countProfileV (countLogVector (profileGraph H r) G) =
        momentPenaltyV (uniformFiniteWeight (H →g G))
          (fun A : NonemptySubset I => TemplateGluing.rootFactor H G (rootGroupSet r A.1)) :=
  profilePenalties_eq_rootFactors H r G hM _ _
    (profileMomentLogCount_countLogVector H r G hM)

theorem densityProfile_penalties_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) (hI : 0 < Fintype.card I) :
    0 ≤ densityProfileU (densityLogVector (profileGraph H r) G) ∧
      0 ≤ densityProfileV (densityLogVector (profileGraph H r) G) := by
  rw [(densityProfile_penalties_eq H r G hM).1, (densityProfile_penalties_eq H r G hM).2]
  exact TemplateGluing.rootFactors_penalties_nonneg H G _ hM (nonemptySubset_card_pos hI)

theorem countProfile_penalties_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) (hI : 0 < Fintype.card I) :
    0 ≤ countProfileU (countLogVector (profileGraph H r) G) ∧
      0 ≤ countProfileV (countLogVector (profileGraph H r) G) := by
  rw [(countProfile_penalties_eq H r G hM).1, (countProfile_penalties_eq H r G hM).2]
  exact TemplateGluing.rootFactors_penalties_nonneg H G _ hM (nonemptySubset_card_pos hI)

end

#print axioms densityProfile_penalties_nonneg
#print axioms countProfile_penalties_nonneg
#print axioms densityProfile_flat_iff
#print axioms countProfile_flat_iff

end EntropyConesInGraphHomomorphismProfiles

