import Papers.EntropyConesInGraphHomomorphismProfiles.RationalSeparation

/-! # Signed error bounds and finite-kernel testing

The test data may have arbitrary real coordinates. Rational coefficients are
obtained from an ambient open set, not by assuming the test halfspaces rational.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {J T : Type} [Fintype J] [Fintype T]

def positiveCoefficientMass (g : J → ℝ) : ℝ := ∑ j, max (g j) 0
def negativeCoefficientMass (g : J → ℝ) : ℝ := ∑ j, max (-g j) 0

theorem coordinate_sandwich_bound (g q d U V : ℝ) (hl : q - U ≤ d) (hu : d ≤ q + V) :
    g * q ≤ g * d + max g 0 * U + max (-g) 0 * V := by
  by_cases hg : 0 ≤ g
  · rw [max_eq_left hg, max_eq_right (neg_nonpos.mpr hg)]
    nlinarith [mul_nonneg hg (sub_nonneg.mpr hl)]
  · have hg' : g ≤ 0 := le_of_not_ge hg
    rw [max_eq_right hg', max_eq_left (neg_nonneg.mpr hg')]
    nlinarith [mul_nonneg (neg_nonneg.mpr hg') (sub_nonneg.mpr hu)]

theorem linear_sandwich_bound (g q d : J → ℝ) (U V : ℝ)
    (h : ∀ j, q j - U ≤ d j ∧ d j ≤ q j + V) :
    coordinateDot g q ≤ coordinateDot g d + positiveCoefficientMass g * U +
      negativeCoefficientMass g * V := by
  have hh := Finset.sum_le_sum (fun j (_hj : j ∈ Finset.univ) =>
    coordinate_sandwich_bound (g j) (q j) (d j) U V (h j).1 (h j).2)
  simpa only [coordinateDot_apply, positiveCoefficientMass, negativeCoefficientMass,
    Finset.sum_add_distrib, ← Finset.sum_mul] using hh

def finiteKernelTests (q : T → J → ℝ) (U V : T → ℝ) : Set (J → ℝ) :=
  {g | ∀ t, coordinateDot g (q t) ≤
    positiveCoefficientMass g * U t + negativeCoefficientMass g * V t}

def orthantPositiveMass (s : J → Bool) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, if s j then ContinuousLinearMap.proj j else 0

def orthantNegativeMass (s : J → Bool) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, if s j then 0 else -ContinuousLinearMap.proj j

theorem coefficientMasses_on_orthant (s : J → Bool) (g : J → ℝ)
    (hg : g ∈ coordinateOrthant s) :
    positiveCoefficientMass g = orthantPositiveMass s g ∧
      negativeCoefficientMass g = orthantNegativeMass s g := by
  constructor
  · unfold positiveCoefficientMass orthantPositiveMass
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj := hg j
    cases hs : s j
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      exact max_eq_right hj
    · simp only [hs, ↓reduceIte] at hj ⊢
      exact max_eq_left hj
  · unfold negativeCoefficientMass orthantNegativeMass
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj := hg j
    cases hs : s j
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.proj_apply] at hj ⊢
      exact max_eq_left (neg_nonneg.mpr hj)
    · simp only [hs, ↓reduceIte] at hj ⊢
      exact max_eq_right (neg_nonpos.mpr hj)

theorem finiteKernelTests_orthant_polyhedral (s : J → Bool)
    (q : T → J → ℝ) (U V : T → ℝ) :
    IsPolyhedralCone ((coordinateOrthant s : Set (J → ℝ)) ∩ finiteKernelTests q U V) := by
  let ell : T → (J → ℝ) →L[ℝ] ℝ :=
    fun t => U t • orthantPositiveMass s + V t • orthantNegativeMass s - coordinateDot (q t)
  have hp : IsPolyhedralCone {g : J → ℝ | ∀ t, 0 ≤ ell t g} :=
    ⟨T, inferInstance, ell, rfl⟩
  have h := (coordinateOrthant_isPolyhedral s).inter hp
  convert h using 1
  ext g
  constructor
  · rintro ⟨hg, ht⟩
    refine ⟨hg, fun t => ?_⟩
    have hb := ht t
    rw [(coefficientMasses_on_orthant s g hg).1,
      (coefficientMasses_on_orthant s g hg).2, coordinateDot_comm] at hb
    change 0 ≤ U t * orthantPositiveMass s g + V t * orthantNegativeMass s g -
      coordinateDot (q t) g
    nlinarith
  · rintro ⟨hg, ht⟩
    refine ⟨hg, fun t => ?_⟩
    have hb := ht t
    change 0 ≤ U t * orthantPositiveMass s g + V t * orthantNegativeMass s g -
      coordinateDot (q t) g at hb
    rw [(coefficientMasses_on_orthant s g hg).1,
      (coefficientMasses_on_orthant s g hg).2, coordinateDot_comm]
    nlinarith

omit [Fintype T] in
theorem negativePolar_subset_finiteKernelTests (C : Set (J → ℝ))
    (q : T → J → ℝ) (U V : T → ℝ)
    (hw : ∀ t, ∃ d ∈ C, ∀ j, q t j - U t ≤ d j ∧ d j ≤ q t j + V t) :
    (negativePolar C : Set (J → ℝ)) ⊆ finiteKernelTests q U V := by
  intro g hg t
  obtain ⟨d, hd, hb⟩ := hw t
  have hlin := linear_sandwich_bound g (q t) d (U t) (V t) hb
  have hnonpos := hg d hd
  linarith

/-- The rational-coefficient obstruction for any finite list of common-event
kernels; all finite host/anchor lists will be instantiated in the final corollary. -/
theorem finiteKernelTests_rational_failure (C : ProperCone ℝ (J → ℝ))
    (hOrth : ∀ x ∈ C, ∀ j, 0 ≤ x j)
    (hNP : ¬ IsPolyhedralCone (C : Set (J → ℝ)))
    (q : T → J → ℝ) (U V : T → ℝ)
    (hw : ∀ t, ∃ d ∈ C, ∀ j, q t j - U t ≤ d j ∧ d j ≤ q t j + V t) :
    ∃ g : J → ℚ, (fun j => (g j : ℝ)) ∈ finiteKernelTests q U V ∧
      ∃ x ∈ C, 0 < coordinateDot (fun j => (g j : ℝ)) x := by
  let D := negativePolar (C : Set (J → ℝ))
  have hDInt : (interior (D : Set (J → ℝ))).Nonempty := negativePolar_interior_nonempty _ hOrth
  have hDNP : ¬ IsPolyhedralCone (D : Set (J → ℝ)) := by
    intro h
    exact hNP ((polyhedral_negativePolar_iff C).mp h)
  let P : (J → Bool) → Set (J → ℝ) :=
    fun s => (coordinateOrthant s : Set (J → ℝ)) ∩ finiteKernelTests q U V
  obtain ⟨s, g, hg, hbad⟩ := exists_rational_polyhedral_relaxation_failure D hDInt hDNP P
    (fun s => finiteKernelTests_orthant_polyhedral s q U V)
    (fun _ _ hx => ⟨hx.2, negativePolar_subset_finiteKernelTests _ q U V hw hx.1⟩)
    (fun _ => Set.inter_subset_left)
  refine ⟨g, hg.2, ?_⟩
  change ¬ ∀ x ∈ C, coordinateDot (fun j => (g j : ℝ)) x ≤ 0 at hbad
  push Not at hbad
  exact hbad

end

#print axioms linear_sandwich_bound
#print axioms finiteKernelTests_rational_failure

end EntropyConesInGraphHomomorphismProfiles

