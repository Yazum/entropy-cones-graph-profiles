import Papers.EntropyConesInGraphHomomorphismProfiles.ProfilePenalties
import Papers.EntropyConesInGraphHomomorphismProfiles.RationalMonomialCompiler

/-! # Executable rational coefficients and graph-observation multiplicities -/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {p : ℕ}

/-- The positive and negative coefficient masses are rational computations. -/
def rationalPositiveMass (g : NonemptySubset (Fin p) → ℚ) : ℚ := ∑ A, max (g A) 0

def rationalNegativeMass (g : NonemptySubset (Fin p) → ℚ) : ℚ := ∑ A, max (-g A) 0

/-- The literal coefficients of H, D_A, T_1, T_2. -/
def profileLinearCoefficients {K : Type*} [CommRing K]
    (g : NonemptySubset (Fin p) → K) (a b : K) : ProfileIndex (Fin p) → K
  | .inl _ => -2 * a
  | .inr (.inl A) => g A - a
  | .inr (.inr j) => if j = 0 then
      (2 * (Fintype.card (NonemptySubset (Fin p)) : K) - 1) * a + 4 * b
    else -((Fintype.card (NonemptySubset (Fin p)) : K) - 1) * a - 2 * b

def comparisonCoefficients (g : NonemptySubset (Fin p) → ℚ) : ProfileIndex (Fin p) → ℚ :=
  profileLinearCoefficients g (rationalPositiveMass g) (rationalNegativeMass g)

/-- Number of template copies in one observation, before identification. -/
def profileBlockDegree (p : ℕ) : ProfileIndex (Fin p) → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr j) => 1 + (j.1 + 1) * Fintype.card (NonemptySubset (Fin p))

/-- Two separate H copies are appended to each side. -/
def comparisonSpares (p : ℕ) : ProfileIndex (Fin p) → ℕ
  | .inl _ => 2
  | .inr _ => 0

def comparisonLeft (g : NonemptySubset (Fin p) → ℚ) (a : ProfileIndex (Fin p)) : ℕ :=
  RationalMonomial.leftMultiplicity (comparisonCoefficients g) a + comparisonSpares p a

def comparisonRight (g : NonemptySubset (Fin p) → ℚ) (a : ProfileIndex (Fin p)) : ℕ :=
  RationalMonomial.rightMultiplicity (comparisonCoefficients g) a + comparisonSpares p a

/-- The unconditional bounded-penalty inequality, on real log observations. -/
noncomputable def comparisonPenalty (g : NonemptySubset (Fin p) → ℚ)
    (y : ProfileIndex (Fin p) → ℝ) : ℝ :=
  (rationalPositiveMass g : ℝ) * densityProfileU y +
    (rationalNegativeMass g : ℝ) * densityProfileV y -
    ∑ A, (g A : ℝ) * profileQ y A

section Proofs

open scoped Classical

variable {K : Type*} [CommRing K]

theorem rationalMass_difference (g : NonemptySubset (Fin p) → ℚ) :
    ∑ A, g A = rationalPositiveMass g - rationalNegativeMass g := by
  unfold rationalPositiveMass rationalNegativeMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hg : 0 ≤ g A
  · rw [max_eq_left hg, max_eq_right (neg_nonpos.mpr hg), sub_zero]
  · have hn := le_of_not_ge hg
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    ring

theorem densityProfileU_coordinates (y : ProfileIndex (Fin p) → K) :
    densityProfileU y =
      (2 * (Fintype.card (NonemptySubset (Fin p)) : K) - 1) * y (.inr (.inr 0)) -
      ((Fintype.card (NonemptySubset (Fin p)) : K) - 1) * y (.inr (.inr 1)) -
      ∑ A, y (.inr (.inl A)) := by
  simp only [densityProfileU, profileU_apply, profileGap_apply,
    profileMomentLogDensity, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, profileQSum_apply, profileQ,
    LinearMap.pi_apply, profileBase, Fin.val_zero, Fin.val_one]
  norm_num only [Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem densityProfileV_coordinates (y : ProfileIndex (Fin p) → K) :
    densityProfileV y = -2 * y (.inl ()) +
      4 * y (.inr (.inr 0)) - 2 * y (.inr (.inr 1)) := by
  simp only [densityProfileV, profileV_apply, profileGap_apply,
    profileMomentLogDensity, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, profileBase, Fin.val_zero, Fin.val_one]
  norm_num only [Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Expansion of the exact penalty, including all observations. -/
theorem profileLinearCoefficients_pairing (g : NonemptySubset (Fin p) → K) (a b : K)
    (hs : ∑ A, g A = a - b) (y : ProfileIndex (Fin p) → K) :
    (∑ i, profileLinearCoefficients g a b i * y i) =
      a * densityProfileU y + b * densityProfileV y - ∑ A, g A * profileQ y A := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two,
    profileLinearCoefficients, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [densityProfileU_coordinates, densityProfileV_coordinates]
  simp only [profileQ, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, profileBase, smul_eq_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring_nf
  rw [← Finset.sum_mul, ← Finset.mul_sum, hs]
  ring

theorem comparisonCoefficients_ratCast (g : NonemptySubset (Fin p) → ℚ) :
    (fun i => (comparisonCoefficients g i : ℝ)) =
      profileLinearCoefficients (fun A => (g A : ℝ))
        (rationalPositiveMass g : ℝ) (rationalNegativeMass g : ℝ) := by
  funext i
  rcases i with u | (A | j)
  · simp [comparisonCoefficients, profileLinearCoefficients]
  · simp [comparisonCoefficients, profileLinearCoefficients]
  · by_cases hj : j = 0 <;> simp [comparisonCoefficients, profileLinearCoefficients, hj]

theorem comparisonCoefficients_pairing (g : NonemptySubset (Fin p) → ℚ)
    (y : ProfileIndex (Fin p) → ℝ) :
    (∑ i, (comparisonCoefficients g i : ℝ) * y i) = comparisonPenalty g y := by
  have hc (i : ProfileIndex (Fin p)) := congrFun (comparisonCoefficients_ratCast g) i
  simp_rw [hc]
  exact profileLinearCoefficients_pairing _ _ _ (by exact_mod_cast rationalMass_difference g) y

theorem profileBlockDegree_eq_flat (i : ProfileIndex (Fin p)) :
    (profileBlockDegree p i : K) = flatProfile (1, (0 : NonemptySubset (Fin p) → K)) i := by
  rcases i with u | (A | j) <;> simp [profileBlockDegree, flatProfile]

theorem comparisonCoefficients_degree_zero (g : NonemptySubset (Fin p) → ℚ) :
    ∑ i, comparisonCoefficients g i * (profileBlockDegree p i : ℚ) = 0 := by
  simp_rw [profileBlockDegree_eq_flat]
  rw [comparisonCoefficients, profileLinearCoefficients_pairing _ _ _ (rationalMass_difference g)]
  simp [densityProfileU, densityProfileV]

theorem comparison_copy_balance (g : NonemptySubset (Fin p) → ℚ) :
    ∑ i, comparisonLeft g i * profileBlockDegree p i =
      ∑ i, comparisonRight g i * profileBlockDegree p i := by
  simp only [comparisonLeft, comparisonRight, add_mul, Finset.sum_add_distrib]
  rw [RationalMonomial.degree_balance _ _ (comparisonCoefficients_degree_zero g)]

@[simp] theorem comparisonLeft_spares (g : NonemptySubset (Fin p) → ℚ) :
    2 ≤ comparisonLeft g (.inl ()) := Nat.le_add_left _ _

@[simp] theorem comparisonRight_spares (g : NonemptySubset (Fin p) → ℚ) :
    2 ≤ comparisonRight g (.inl ()) := Nat.le_add_left _ _

theorem comparison_iff_penalty (g : NonemptySubset (Fin p) → ℚ)
    {t : ProfileIndex (Fin p) → ℝ} (ht : ∀ i, 0 < t i) :
    RationalMonomial.monomial (comparisonLeft g) t ≤
      RationalMonomial.monomial (comparisonRight g) t ↔
      0 ≤ comparisonPenalty g (fun i => -Real.log (t i)) := by
  unfold comparisonLeft comparisonRight
  rw [RationalMonomial.common_factors_comparison_iff _ _ _ ht,
    RationalMonomial.comparison_iff _ ht, comparisonCoefficients_pairing]

theorem strict_comparison_iff_penalty (g : NonemptySubset (Fin p) → ℚ)
    {t : ProfileIndex (Fin p) → ℝ} (ht : ∀ i, 0 < t i) :
    RationalMonomial.monomial (comparisonRight g) t <
      RationalMonomial.monomial (comparisonLeft g) t ↔
      comparisonPenalty g (fun i => -Real.log (t i)) < 0 := by
  simpa only [not_le] using not_congr (comparison_iff_penalty g ht)

end Proofs

#print axioms comparison_iff_penalty
#print axioms comparison_copy_balance

-- Reduction of the actual compiler succeeds without noncomputable choice.
#eval (comparisonLeft (p := 1) (fun _ => 1) (.inl ()),
  comparisonRight (p := 1) (fun _ => 1) (.inl ()))

end EntropyConesInGraphHomomorphismProfiles

