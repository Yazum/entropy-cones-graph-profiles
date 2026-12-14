import Papers.EntropyConesInGraphHomomorphismProfiles.VerifiedMain

/-! # The unconditional inequality and the logarithmic ratio in §7

The full product alphabet, including unused letters, sets the reference law.
For the converse it suffices to specialize to laws of root variables of a
rigid template. Its ordinary finite hosts realize every point of the zero
slice in the closed cone.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

variable {p : ℕ}

/-- The input sign of Theorem 1.3 on every finite law. -/
def Valid (c : NonemptySubset (Fin p) → ℚ) : Prop :=
  ∀ (Ω : Type) (_ : Fintype Ω) (β : Fin p → Type) (_ : ∀ i, Fintype (β i))
    (w : Ω → ℝ) (X : Ω → ∀ i, β i), (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
      (∑ A, (c A : ℝ) * entropyVector w X A.1) ≥ 0

theorem valid_iff (c : NonemptySubset (Fin p) → ℚ) :
    Valid c ↔ InformationInequalityValid (-c) := by
  simp only [Valid, InformationInequalityValid, Pi.neg_apply, Rat.cast_neg, neg_mul,
    Finset.sum_neg_distrib, neg_nonpos, ge_iff_le]

/-- The transpose of the inverse coordinate map is applied to minus c. -/
def gamma (c : NonemptySubset (Fin p) → ℚ) :=
  informationToRelativeCoefficients (-c)

theorem gamma_pairing (c : NonemptySubset (Fin p) → ℚ)
    (x : NonemptySubset (Fin p) → ℝ) :
    (∑ A, (gamma c A : ℝ) * x A) =
      -∑ A, (c A : ℝ) * entropyRelativeMap (extendNonemptyCoordinates x) A.1 := by
  rw [gamma, informationToRelative_pairing]
  simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem valid_iff_relative (hp : 0 < p) (c : NonemptySubset (Fin p) → ℚ) :
    Valid c ↔ ValidRelativeInequality (fun A => (gamma c A : ℝ)) :=
  (valid_iff c).trans (informationInequalityValid_iff_relative (tightModularInput p hp) (-c))

/-- The right hand condition of Lemma 7.1, with arbitrary finite nonempty
alphabets and with no restriction on atoms of the joint law. -/
def AllLaws (g : NonemptySubset (Fin p) → ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (β : Fin p → Type) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, β i), (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
    let r := fun i => uniformFiniteWeight (β i)
    let Z := marginalObservationFactor w X r
    coordinateDot g (fun A => marginalLogSecondMoment w X r A.1) ≤
      positiveCoefficientMass g * momentPenaltyU w Z +
      negativeCoefficientMass g * momentPenaltyV w Z

private theorem on_profiles {g : NonemptySubset (Fin p) → ℝ} (hg : AllLaws g)
    {V : Type} [Fintype V] {k : ℕ} (H : SimpleGraph V) (r : (Fin p × Fin k) ↪ V) :
    FiniteHostPenaltyValidity H r g := by
  intro W _ _ G hM
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  have hfac : marginalObservationFactor (uniformFiniteWeight (H →g G))
      (homRootVariables H G r) (fun _ : Fin p => uniformFiniteWeight (Fin k → W)) =
      fun A : NonemptySubset (Fin p) => TemplateGluing.rootFactor H G (rootGroupSet r A.1) := by
    funext A f
    exact marginalFactor_homRootVariables H G r A f
  have hb := hg (H →g G) (fun _ => Fin k → W) (uniformFiniteWeight (H →g G))
    (homRootVariables H G r) (fun f => (uniformFiniteWeight_pos f).le) uniformFiniteWeight_sum
  rw [densityComparisonFunctional_apply, sub_nonneg,
    (densityProfile_penalties_eq H r G hM).1, (densityProfile_penalties_eq H r G hM).2]
  simpa only [marginalLogSecondMoment, marginalSecondMoment_homRootVariables,
    profileQ_densityLogVector H r G hM, coordinateDot_apply, hfac] using hb

/-- Lemma 7.1 (`lem:uncond`). The coefficient vector may even be real. -/
theorem unconditional_iff (hp : 0 < p) (g : NonemptySubset (Fin p) → ℝ) :
    ValidRelativeInequality g ↔ AllLaws g := by
  have hI : 0 < Fintype.card (Fin p) := by simpa using hp
  constructor
  · intro hg Ω _ β _ _ w X hw hsum
    let r := fun i => uniformFiniteWeight (β i)
    obtain ⟨d, hd, hb⟩ := common_relativeEntropyCone_bounds (tightModularInput p hp)
      hw hsum X r (fun _ y => uniformFiniteWeight_pos y)
      (fun _ => uniformFiniteWeight_sum) hI
    have hd' : restrictNonemptyLinear d ∈ nonemptyRelativeEntropyCone := by
      change extendNonemptyLinear (restrictNonemptyLinear d) ∈ relativeEntropyCone
      rwa [extend_restrict_normalized d (relativeEntropyCone_normalized hd)]
    have h := linear_sandwich_bound g (fun A => marginalLogSecondMoment w X r A.1)
      (restrictNonemptyLinear d) _ _ hb
    exact h.trans (add_le_add_left (add_le_of_nonpos_left (hg _ hd')) _)
  intro hg
  obtain ⟨_, H, r, z, hH, _, _, hz, hstar, _⟩ :=
    exists_profile_template p 1 hp (by decide)
  exact (unconditional_relativeInequality_iff (tightModularInput p hp) H hH r
    (by decide) hI z hz hstar g).mpr (on_profiles hg H r)

open RationalMonomial in
/-- Equation `eq:ratio`, before adjoining the two spare copies on each side. -/
theorem log_ratio (g : NonemptySubset (Fin p) → ℚ)
    {t : ProfileIndex (Fin p) → ℝ} (ht : ∀ i, 0 < t i) :
    Real.log (monomial (rightMultiplicity (comparisonCoefficients g)) t /
      monomial (leftMultiplicity (comparisonCoefficients g)) t) =
      (denominator (comparisonCoefficients g) : ℝ) *
        comparisonPenalty g (fun i => -Real.log (t i)) := by
  rw [Real.log_div (monomial_pos ht _).ne' (monomial_pos ht _).ne',
    ← neg_sub, log_ratio_identity _ ht, comparisonCoefficients_pairing, neg_mul, neg_neg]

#print axioms valid_iff_relative
#print axioms gamma_pairing
#print axioms unconditional_iff
#print axioms log_ratio

end EntropyConesInGraphHomomorphismProfiles.Geometry
