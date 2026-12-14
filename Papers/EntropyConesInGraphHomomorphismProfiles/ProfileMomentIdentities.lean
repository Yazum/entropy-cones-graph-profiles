import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileGraphs
import Papers.EntropyConesInGraphHomomorphismProfiles.GroupedRootLaws

/-! # Exact logarithmic profile identities

These equations connect the actual finite ordinary hosts to the common-event
coordinates. All logarithmic identities retain positive H-count explicitly.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

namespace TemplateGluing

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]

theorem rootCommonMoment_pos (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    (hM : 0 < homCount H G) (j : ℕ) :
    0 < rootCommonMoment H G S j := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  unfold rootCommonMoment finiteExpectation
  exact Finset.sum_pos (fun f _ => mul_pos (uniformFiniteWeight_pos f)
    (pow_pos (Finset.prod_pos fun i _ => rootFactor_pos H G (S i) hM f) _))
    Finset.univ_nonempty

theorem rootSecondMoment_pos (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    [Nonempty W] (hM : 0 < homCount H G) : 0 < rootSecondMoment H G S := by
  rw [rootSecondMoment_eq]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
    (rootCollision_pos H G S hM)

/-- Equation (density T) for every natural attachment multiplicity. -/
theorem homDensity_momentGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    [Nonempty W] (hM : 0 < homCount H G) (j : ℕ) :
    homDensity (momentGraph H S j) G =
      homDensity H G ^ (1 + j * Fintype.card I) *
        (∏ i, rootSecondMoment H G (S i) ^ j) * rootCommonMoment H G S j := by
  unfold momentGraph
  rw [homDensity_eq_root_moment H _ G hM]
  have hprod : (fun f : H →g G =>
      ∏ q : I × Fin j, rootProbability H G (S q.1) (rootObservation H G (S q.1) f)) =
      fun f => (∏ i, rootCollision H G (S i) ^ j) * (∏ i, rootFactor H G (S i) f) ^ j :=
    funext (repeated_root_product H G S hM j)
  rw [hprod, finiteExpectation_const_mul]
  have he : Fintype.card I * j + 1 = 1 + j * Fintype.card I := by
    rw [Nat.mul_comm, Nat.add_comm]
  have hnprod :
      (∏ q : I × Fin j, (Fintype.card W : ℝ) ^ Fintype.card (S q.1)) =
        ∏ i, ((Fintype.card W : ℝ) ^ Fintype.card (S i)) ^ j := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ _q : Fin j, (Fintype.card W : ℝ) ^ Fintype.card (S i)) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnprod]
  simp only [Fintype.card_prod, Fintype.card_fin, he, rootSecondMoment_eq,
    mul_pow, Finset.prod_mul_distrib, rootCommonMoment]
  ring

theorem log_homCount_doubleGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) :
    Real.log (homCount (doubleGraph H S) G : ℝ) =
      2 * Real.log (homCount H G : ℝ) + Real.log (rootCollision H G S) := by
  rw [homCount_doubleGraph H G S hM]
  change Real.log ((homCount H G : ℝ) ^ 2 * rootCollision H G S) = _
  rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))
      (rootCollision_pos H G S hM).ne', Real.log_pow]
  norm_num

theorem log_homDensity_doubleGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    [Nonempty W] (hM : 0 < homCount H G) :
    Real.log (homDensity (doubleGraph H S) G) =
      2 * Real.log (homDensity H G) + Real.log (rootSecondMoment H G S) := by
  have ht : 0 < homDensity H G := (homDensity_pos_iff H G).mpr ((homCount_pos_iff H G).mp hM)
  rw [homDensity_doubleGraph H G S hM,
    Real.log_mul (pow_ne_zero _ ht.ne') (rootSecondMoment_pos H G S hM).ne',
    Real.log_pow]
  norm_num

theorem log_homCount_momentGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    (hM : 0 < homCount H G) (j : ℕ) :
    Real.log (homCount (momentGraph H S j) G : ℝ) =
      (1 + (j : ℝ) * Fintype.card I) * Real.log (homCount H G : ℝ) +
        (j : ℝ) * ∑ i, Real.log (rootCollision H G (S i)) +
        Real.log (rootCommonMoment H G S j) := by
  have hc (i : I) : rootCollision H G (S i) ≠ 0 := (rootCollision_pos H G (S i) hM).ne'
  rw [homCount_momentGraph H G S hM j,
    Real.log_mul (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i)))
      (rootCommonMoment_pos H G S hM j).ne',
    Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i)),
    Real.log_pow, Real.log_prod (fun i _ => pow_ne_zero j (hc i))]
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Finset.mul_sum]

theorem log_homDensity_momentGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    [Nonempty W] (hM : 0 < homCount H G) (j : ℕ) :
    Real.log (homDensity (momentGraph H S j) G) =
      (1 + (j : ℝ) * Fintype.card I) * Real.log (homDensity H G) +
        (j : ℝ) * ∑ i, Real.log (rootSecondMoment H G (S i)) +
        Real.log (rootCommonMoment H G S j) := by
  have ht : 0 < homDensity H G := (homDensity_pos_iff H G).mpr ((homCount_pos_iff H G).mp hM)
  have hc (i : I) : rootSecondMoment H G (S i) ≠ 0 := (rootSecondMoment_pos H G (S i) hM).ne'
  rw [homDensity_momentGraph H G S hM j,
    Real.log_mul (mul_ne_zero (pow_ne_zero _ ht.ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i)))
      (rootCommonMoment_pos H G S hM j).ne',
    Real.log_mul (pow_ne_zero _ ht.ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i)),
    Real.log_pow, Real.log_prod (fun i _ => pow_ne_zero j (hc i))]
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Finset.mul_sum]

end TemplateGluing

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

omit [Fintype I] [Fintype V] [Fintype W] in
@[simp] theorem profileBase_countLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) :
    profileBase (countLogVector (profileGraph H r) G) = Real.log (homCount H G : ℝ) := rfl

omit [Fintype I] [Fintype V] [Fintype W] in
@[simp] theorem profileBase_densityLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) :
    profileBase (densityLogVector (profileGraph H r) G) = -Real.log (homDensity H G) := rfl

omit [Fintype I] in
theorem profileQ_countLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) (A : NonemptySubset I) :
    profileQ (countLogVector (profileGraph H r) G) A =
      -Real.log (TemplateGluing.rootCollision H G (rootGroupSet r A.1)) := by
  change 2 * Real.log (homCount H G : ℝ) -
    Real.log (homCount (TemplateGluing.doubleGraph H (rootGroupSet r A.1)) G : ℝ) = _
  rw [TemplateGluing.log_homCount_doubleGraph H G _ hM]
  ring

omit [Fintype I] in
theorem profileQ_densityLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) (A : NonemptySubset I) :
    profileQ (densityLogVector (profileGraph H r) G) A =
      Real.log (TemplateGluing.rootSecondMoment H G (rootGroupSet r A.1)) := by
  change 2 * (-Real.log (homDensity H G)) -
    (-Real.log (homDensity (TemplateGluing.doubleGraph H (rootGroupSet r A.1)) G)) = _
  rw [TemplateGluing.log_homDensity_doubleGraph H G _ hM]
  ring

theorem profileMomentLogCount_countLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) (j : Fin 2) :
    profileMomentLogCount j (countLogVector (profileGraph H r) G) =
      Real.log (TemplateGluing.rootCommonMoment H G
        (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1)) := by
  simp only [profileMomentLogCount, LinearMap.neg_apply, profileMomentLogDensity,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, profileBase_countLogVector,
    profileQSum_apply, profileQ_countLogVector H r G hM, LinearMap.proj_apply]
  change -(_ - _ - Real.log (homCount (TemplateGluing.momentGraph H
    (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1)) G : ℝ)) = _
  rw [TemplateGluing.log_homCount_momentGraph H G _ hM]
  simp only [Finset.sum_neg_distrib]
  ring

theorem profileMomentLogDensity_densityLogVector (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) (j : Fin 2) :
    profileMomentLogDensity j (densityLogVector (profileGraph H r) G) =
      Real.log (TemplateGluing.rootCommonMoment H G
        (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1)) := by
  simp only [profileMomentLogDensity, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, profileBase_densityLogVector, profileQSum_apply,
    profileQ_densityLogVector H r G hM, LinearMap.proj_apply]
  change _ - _ - (-Real.log (homDensity (TemplateGluing.momentGraph H
    (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1)) G)) = _
  rw [TemplateGluing.log_homDensity_momentGraph H G _ hM]
  ring

end

#print axioms TemplateGluing.homDensity_momentGraph
#print axioms profileMomentLogCount_countLogVector
#print axioms profileMomentLogDensity_densityLogVector

end EntropyConesInGraphHomomorphismProfiles

