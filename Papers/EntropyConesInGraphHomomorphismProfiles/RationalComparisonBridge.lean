import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyInequalityTransform
import Papers.EntropyConesInGraphHomomorphismProfiles.RationalComparisonCompiler
import Papers.EntropyConesInGraphHomomorphismProfiles.UnconditionalComparison

/-! # The executable rational compiler on the genuine graph observations -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {p : ℕ}

theorem rationalPositiveMass_cast (g : NonemptySubset (Fin p) → ℚ) :
    (rationalPositiveMass g : ℝ) = positiveCoefficientMass (fun A => (g A : ℝ)) := by
  simp only [rationalPositiveMass, positiveCoefficientMass, Rat.cast_sum, Rat.cast_max, Rat.cast_zero]

theorem rationalNegativeMass_cast (g : NonemptySubset (Fin p) → ℚ) :
    (rationalNegativeMass g : ℝ) = negativeCoefficientMass (fun A => (g A : ℝ)) := by
  simp only [rationalNegativeMass, negativeCoefficientMass, Rat.cast_sum, Rat.cast_max,
    Rat.cast_neg, Rat.cast_zero]

theorem comparisonPenalty_eq_functional (g : NonemptySubset (Fin p) → ℚ)
    (y : ProfileIndex (Fin p) → ℝ) :
    comparisonPenalty g y = densityComparisonFunctional (fun A => (g A : ℝ)) y := by
  simp only [comparisonPenalty, densityComparisonFunctional_apply,
    rationalPositiveMass_cast, rationalNegativeMass_cast, coordinateDot_apply]

theorem comparison_iff_functional (g : NonemptySubset (Fin p) → ℚ)
    {t : ProfileIndex (Fin p) → ℝ} (ht : ∀ i, 0 < t i) :
    RationalMonomial.monomial (comparisonLeft g) t ≤
      RationalMonomial.monomial (comparisonRight g) t ↔
      0 ≤ densityComparisonFunctional (fun A => (g A : ℝ)) (fun i => -Real.log (t i)) := by
  rw [comparison_iff_penalty g ht, comparisonPenalty_eq_functional]

theorem strict_comparison_iff_functional (g : NonemptySubset (Fin p) → ℚ)
    {t : ProfileIndex (Fin p) → ℝ} (ht : ∀ i, 0 < t i) :
    RationalMonomial.monomial (comparisonRight g) t <
      RationalMonomial.monomial (comparisonLeft g) t ↔
      densityComparisonFunctional (fun A => (g A : ℝ)) (fun i => -Real.log (t i)) < 0 := by
  rw [strict_comparison_iff_penalty g ht, comparisonPenalty_eq_functional]

variable {V W : Type} [Fintype V] [Fintype W] [Nonempty W] {k : ℕ}

/-- The polynomial comparison uses precisely the real homomorphism densities
of H, all D_A, T_1 and T_2, including the two common H factors. -/
theorem comparison_homDensity_iff (g : NonemptySubset (Fin p) → ℚ)
    (H : SimpleGraph V) (r : (Fin p × Fin k) ↪ V) (G : SimpleGraph W)
    (hM : 0 < homCount H G) :
    (∏ i, homDensity (profileGraph H r i) G ^ comparisonLeft g i) ≤
      (∏ i, homDensity (profileGraph H r i) G ^ comparisonRight g i) ↔
      0 ≤ densityComparisonFunctional (fun A => (g A : ℝ))
        (densityLogVector (profileGraph H r) G) := by
  have ht := (positiveProfile_iff_density (profileGraph H r) G).mp
    ((profileGraph_positive_iff H r G).mpr hM)
  exact comparison_iff_functional g ht

theorem strict_comparison_homDensity_iff (g : NonemptySubset (Fin p) → ℚ)
    (H : SimpleGraph V) (r : (Fin p × Fin k) ↪ V) (G : SimpleGraph W)
    (hM : 0 < homCount H G) :
    (∏ i, homDensity (profileGraph H r i) G ^ comparisonRight g i) <
      (∏ i, homDensity (profileGraph H r i) G ^ comparisonLeft g i) ↔
      densityComparisonFunctional (fun A => (g A : ℝ))
        (densityLogVector (profileGraph H r) G) < 0 := by
  have ht := (positiveProfile_iff_density (profileGraph H r) G).mp
    ((profileGraph_positive_iff H r G).mpr hM)
  exact strict_comparison_iff_functional g ht

omit [Fintype W] [Nonempty W] in
theorem validRelative_iff_compiled_finite_hosts
    (hMC : TightPartPreservesAlmostEntropic (Fin p))
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (Fin p × Fin k) ↪ V) (hk : 0 < k) (hp : 0 < p)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (g : NonemptySubset (Fin p) → ℚ) :
    ValidRelativeInequality (fun A => (g A : ℝ)) ↔
      ∀ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
        0 < homCount H G →
          (∏ i, homDensity (profileGraph H r i) G ^ comparisonLeft g i) ≤
            (∏ i, homDensity (profileGraph H r i) G ^ comparisonRight g i) := by
  rw [unconditional_relativeInequality_iff hMC H hH r hk (by simpa using hp) z hz hstar]
  constructor
  · intro hv W hW hn G hM
    exact (comparison_homDensity_iff g H r G hM).mpr (hv W hW hn G hM)
  · intro hv W hW hn G hM
    exact (comparison_homDensity_iff g H r G hM).mp (hv W hW hn G hM)


omit [Fintype V] [Fintype W] [Nonempty W] in
theorem validRelativeInequality_iff_full (g : NonemptySubset (Fin p) → ℝ) :
    ValidRelativeInequality g ↔
      ∀ x ∈ relativeEntropyCone (I := Fin p), ∑ A, g A * x A.1 ≤ 0 := by
  constructor
  · intro hv x hx
    have hh := hv (restrictNonemptyLinear x) (by
      change extendNonemptyLinear (restrictNonemptyLinear x) ∈ relativeEntropyCone
      rwa [extend_restrict_normalized x (relativeEntropyCone_normalized hx)])
    simpa only [coordinateDot_apply, restrictNonemptyLinear_apply] using hh
  · intro hv x hx
    change extendNonemptyLinear x ∈ relativeEntropyCone at hx
    have hh := hv _ hx
    have he (A : NonemptySubset (Fin p)) : extendNonemptyLinear x A.1 = x A := by
      simp only [extendNonemptyLinear_apply, extendNonemptyCoordinates, dif_pos A.2]
    simpa only [coordinateDot_apply, he] using hh

/- The effective transformation starts with the original rational information
inequality, and ends with natural multiplicities on the actual graph observations. -/
omit [Fintype W] [Nonempty W] in
theorem information_valid_iff_compiled_finite_hosts
    (hMC : TightPartPreservesAlmostEntropic (Fin p))
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (Fin p × Fin k) ↪ V) (hk : 0 < k) (hp : 0 < p)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (a : NonemptySubset (Fin p) → ℚ) :
    (∀ h ∈ almostEntropicCone (Fin p), ∑ A, (a A : ℝ) * h A.1 ≤ 0) ↔
      ∀ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
        0 < homCount H G →
          (∏ i, homDensity (profileGraph H r i) G ^
            comparisonLeft (informationToRelativeCoefficients a) i) ≤
          (∏ i, homDensity (profileGraph H r i) G ^
            comparisonRight (informationToRelativeCoefficients a) i) := by
  rw [informationToRelative_valid_iff hMC a, ← validRelativeInequality_iff_full]
  exact validRelative_iff_compiled_finite_hosts hMC H hH r hk hp z hz hstar _
end

#print axioms comparison_homDensity_iff
#print axioms strict_comparison_homDensity_iff
#print axioms validRelative_iff_compiled_finite_hosts
#print axioms information_valid_iff_compiled_finite_hosts
#print axioms comparisonLeft
#print axioms comparisonRight
#print axioms informationToRelativeCoefficients

end EntropyConesInGraphHomomorphismProfiles



