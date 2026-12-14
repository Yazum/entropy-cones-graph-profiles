import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledGraphMoments

/-! # Common-event inequalities imply comparisons of the actual compiled graphs -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
noncomputable section
open AnchoredTemplateGluing
local instance (priority := high) compiledForwardDecEqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {p : ℕ} {V W : Type} [Fintype V] [Fintype W] [Nonempty W]

set_option maxHeartbeats 1000000

def anchorProfileLog (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) : ProfileIndex (Fin p) → ℝ :=
  fun a => -Real.log (anchorProfileMoment H A r G y a)

theorem anchorProfileLog_q (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) :
    profileQ (anchorProfileLog H A r G y) = anchorKernelQ H A r G y := by
  funext S
  change 2 * (-Real.log (anchorProfileMoment H A r G y (.inl ()))) -
    (-Real.log (anchorProfileMoment H A r G y (.inr (.inl S)))) = _
  rw [anchorProfileMoment_H H A r G y hM, anchorProfileMoment_D H A r G y hM]
  simp only [Real.log_one, neg_zero, mul_zero, zero_sub, neg_neg]
  rfl

theorem anchorProfileLog_moment (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) (j : Fin 2) :
    profileMomentLogDensity j (anchorProfileLog H A r G y) =
      Real.log (anchorProductMoment H A r G y (j.val + 1)) := by
  have hQ (S : NonemptySubset (Fin p)) := (anchorSecondMoment_pos H A r G y hM S).ne'
  have hprod : (∏ S, anchorSecondMoment H A r G y S) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ => hQ S
  simp only [profileMomentLogDensity, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, profileQSum_apply, anchorProfileLog_q H A r G y hM]
  change (1 + ((j.val + 1 : ℕ) : ℝ) * Fintype.card (NonemptySubset (Fin p))) *
    (-Real.log (anchorProfileMoment H A r G y (.inl ()))) -
      ((j.val + 1 : ℕ) : ℝ) * ∑ S, anchorKernelQ H A r G y S -
        (-Real.log (anchorProfileMoment H A r G y (.inr (.inr j)))) = _
  rw [anchorProfileMoment_H H A r G y hM, anchorProfileMoment_T H A r G y hM,
    Real.log_mul (pow_ne_zero _ hprod) (anchorProductMoment_pos H A r G y hM _).ne',
    Real.log_pow, Real.log_prod (fun S _ => hQ S)]
  have hlog (S : NonemptySubset (Fin p)) : Real.log (anchorSecondMoment H A r G y S) =
      anchorKernelQ H A r G y S := rfl
  simp only [hlog, Real.log_one]
  ring

theorem anchorProfileLog_penalties (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) :
    densityProfileU (anchorProfileLog H A r G y) = anchorKernelU H A r G y ∧
    densityProfileV (anchorProfileLog H A r G y) = anchorKernelV H A r G y := by
  have h1 := anchorProductMoment_pos H A r G y hM 1
  have h2 := anchorProductMoment_pos H A r G y hM 2
  have hgap : momentGap (uniformFiniteWeight (AnchorHom H A G y)) (anchorKernelFactors H A r G y) =
      Real.log (anchorProductMoment H A r G y 2) -
        2 * Real.log (anchorProductMoment H A r G y 1) := by
    simp only [anchorProductMoment, pow_one] at h1 h2 ⊢
    unfold momentGap
    rw [Real.log_div h2.ne' (pow_ne_zero _ h1.ne'), Real.log_pow]
    norm_num
  simp only [densityProfileU, densityProfileV, profileU_apply, profileV_apply,
    profileGap_apply, anchorProfileLog_moment H A r G y hM, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.reduceAdd, anchorKernelU, anchorKernelV, momentPenaltyU, momentPenaltyV,
    hgap, anchorProductMoment, pow_one, and_self]

theorem anchor_monomial_comparison_iff (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y))
    (g : NonemptySubset (Fin p) → ℚ) :
    RationalMonomial.monomial (comparisonLeft g)
      (anchorProfileMoment H A r G y) ≤
    RationalMonomial.monomial (comparisonRight g)
      (anchorProfileMoment H A r G y) ↔
    coordinateDot (fun S => (g S : ℝ)) (anchorKernelQ H A r G y) ≤
      positiveCoefficientMass (fun S => (g S : ℝ)) * anchorKernelU H A r G y +
      negativeCoefficientMass (fun S => (g S : ℝ)) * anchorKernelV H A r G y := by
  rw [comparison_iff_functional _ (anchorProfileMoment_pos H A r G y hM)]
  change 0 ≤ densityComparisonFunctional (fun S => (g S : ℝ)) (anchorProfileLog H A r G y) ↔ _
  rw [densityComparisonFunctional_apply, (anchorProfileLog_penalties H A r G y hM).1,
    (anchorProfileLog_penalties H A r G y hM).2, anchorProfileLog_q H A r G y hM]
  exact sub_nonneg

omit [Nonempty W] in
theorem anchor_block_products (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) :
    (∏ b, anchorNormalizedMoment H A
      (withSparesInterfaces (profileBlockInterfaces r n)) G y b) =
      RationalMonomial.monomial n (anchorProfileMoment H A r G y) := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  have hsp (j : Fin 2) : anchorNormalizedMoment H A
      (withSparesInterfaces (profileBlockInterfaces r n)) G y (.inr j) = 1 := by
    simp [anchorNormalizedMoment, WithSparesIndex,
      finiteExpectation_const _ uniformFiniteWeight_sum]
  rw [Fintype.prod_sum_type]
  simp only [hsp, Finset.prod_const_one, mul_one]
  change (∏ b : ProfileBlock n, anchorProfileMoment H A r G y b.1) = _
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, RationalMonomial.monomial]

attribute [-instance] compiledForwardDecEqFin

theorem compiledGraph_le_of_anchorKernel_bounds (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) (G : SimpleGraph W)
    (hRA : Disjoint (Set.range r) A)
    (hb : ∀ y : A → W, 0 < Nat.card (AnchorHom H A G y) →
      coordinateDot (fun S => (g S : ℝ)) (anchorKernelQ H A r G y) ≤
        positiveCoefficientMass (fun S => (g S : ℝ)) * anchorKernelU H A r G y +
        negativeCoefficientMass (fun S => (g S : ℝ)) * anchorKernelV H A r G y) :
    homDensity (compiledLeftGraph H A r g) G ≤ homDensity (compiledRightGraph H A r g) G := by
  apply homDensity_le_of_anchor_normalizedMoments_le
  · intro b j
    cases b with
    | inl b => exact profileBlockInterfaces_disjoint A r _ hRA b j
    | inr b => exact j.elim
  · intro b j
    cases b with
    | inl b => exact profileBlockInterfaces_disjoint A r _ hRA b j
    | inr b => exact j.elim
  · rw [total_copies_withSpares, total_copies_withSpares, compiled_raw_copy_balance]
  · intro y hM
    rw [anchor_block_products H A r _ G y hM, anchor_block_products H A r _ G y hM]
    have hh := (anchor_monomial_comparison_iff H A r G y hM g).mpr (hb y hM)
    have hsp : RationalMonomial.monomial (comparisonSpares p)
        (anchorProfileMoment H A r G y) = 1 := by
      simp [RationalMonomial.monomial, Fintype.prod_sum_type, comparisonSpares,
        anchorProfileMoment_H H A r G y hM]
    change RationalMonomial.monomial
        (fun a => RationalMonomial.leftMultiplicity (comparisonCoefficients g) a + comparisonSpares p a)
        (anchorProfileMoment H A r G y) ≤
      RationalMonomial.monomial
        (fun a => RationalMonomial.rightMultiplicity (comparisonCoefficients g) a + comparisonSpares p a)
        (anchorProfileMoment H A r G y) at hh
    rw [RationalMonomial.monomial_add, RationalMonomial.monomial_add, hsp, mul_one, mul_one] at hh
    exact hh

theorem compiledGraph_le_of_validRelativeInequality
    (hMC : TightPartPreservesAlmostEntropic (Fin p)) (hp : 0 < p)
    (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (g : NonemptySubset (Fin p) → ℚ) (G : SimpleGraph W)
    (hRA : Disjoint (Set.range r) A)
    (hg : ValidRelativeInequality (fun S => (g S : ℝ))) :
    homDensity (compiledLeftGraph H A r g) G ≤ homDensity (compiledRightGraph H A r g) G := by
  apply compiledGraph_le_of_anchorKernel_bounds H A r g G hRA
  intro y hM
  obtain ⟨d, hd, hb⟩ := anchorKernel_common_bounds hMC H A r G y hM (by simpa using hp)
  have hlin := linear_sandwich_bound (fun S => (g S : ℝ)) (anchorKernelQ H A r G y) d
    (anchorKernelU H A r G y) (anchorKernelV H A r G y) hb
  have hv := hg d hd
  linarith

end
#print axioms compiledGraph_le_of_anchorKernel_bounds
#print axioms compiledGraph_le_of_validRelativeInequality
end EntropyConesInGraphHomomorphismProfiles




