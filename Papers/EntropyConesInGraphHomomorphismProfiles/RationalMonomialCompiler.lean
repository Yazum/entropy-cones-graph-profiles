import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # An executable rational-form to monomial-comparison compiler -/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace RationalMonomial

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A positive common denominator, computed without any choice. -/
def denominator (c : J → ℚ) : ℕ := ∏ j, (c j).den

/-- Multiplying by all the other denominators avoids any rounding or division. -/
def integerCoefficient (c : J → ℚ) (j : J) : ℤ :=
  (c j).num * (∏ i ∈ Finset.univ.erase j, (c i).den : ℕ)

def leftMultiplicity (c : J → ℚ) (j : J) : ℕ := (integerCoefficient c j).toNat

def rightMultiplicity (c : J → ℚ) (j : J) : ℕ := (-integerCoefficient c j).toNat

def monomial {K : Type*} [CommMonoid K] (n : J → ℕ) (t : J → K) : K := ∏ j, t j ^ n j

omit [DecidableEq J] in
theorem denominator_pos (c : J → ℚ) : 0 < denominator c := by
  exact Finset.prod_pos fun j _ => (c j).den_pos

theorem integerCoefficient_rat (c : J → ℚ) (j : J) :
    (integerCoefficient c j : ℚ) = (denominator c : ℚ) * c j := by
  have hp := Finset.mul_prod_erase Finset.univ (fun i => (c i).den) (Finset.mem_univ j)
  unfold integerCoefficient denominator
  rw [Int.cast_mul, Int.cast_natCast, ← hp, Nat.cast_mul]
  conv_rhs => rw [← (c j).num_div_den]
  have hd : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).den_nz
  field_simp

theorem integerCoefficient_real (c : J → ℚ) (j : J) :
    (integerCoefficient c j : ℝ) = (denominator c : ℝ) * (c j : ℝ) := by
  exact_mod_cast integerCoefficient_rat c j

theorem multiplicity_difference (c : J → ℚ) (j : J) :
    (leftMultiplicity c j : ℤ) - rightMultiplicity c j = integerCoefficient c j := by
  unfold leftMultiplicity rightMultiplicity
  omega

theorem multiplicity_difference_real (c : J → ℚ) (j : J) :
    (leftMultiplicity c j : ℝ) - rightMultiplicity c j =
      (denominator c : ℝ) * (c j : ℝ) := by
  rw [← integerCoefficient_real]
  exact_mod_cast multiplicity_difference c j

omit [DecidableEq J] in
theorem monomial_pos {t : J → ℝ} (ht : ∀ j, 0 < t j) (n : J → ℕ) :
    0 < monomial n t := Finset.prod_pos fun j _ => pow_pos (ht j) _

omit [DecidableEq J] in
theorem log_monomial {t : J → ℝ} (ht : ∀ j, 0 < t j) (n : J → ℕ) :
    Real.log (monomial n t) = ∑ j, (n j : ℝ) * Real.log (t j) := by
  rw [monomial, Real.log_prod (fun j _ => (pow_pos (ht j) (n j)).ne')]
  simp only [Real.log_pow]

theorem log_ratio_identity (c : J → ℚ) {t : J → ℝ} (ht : ∀ j, 0 < t j) :
    Real.log (monomial (leftMultiplicity c) t) - Real.log (monomial (rightMultiplicity c) t) =
      -(denominator c : ℝ) * (∑ j, (c j : ℝ) * (-Real.log (t j))) := by
  rw [log_monomial ht, log_monomial ht, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, multiplicity_difference_real]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem comparison_iff (c : J → ℚ) {t : J → ℝ} (ht : ∀ j, 0 < t j) :
    monomial (leftMultiplicity c) t ≤ monomial (rightMultiplicity c) t ↔
      0 ≤ ∑ j, (c j : ℝ) * (-Real.log (t j)) := by
  rw [← Real.log_le_log_iff (monomial_pos ht _) (monomial_pos ht _), ← sub_nonpos]
  rw [log_ratio_identity c ht]
  have hd : (0 : ℝ) < denominator c := Nat.cast_pos.mpr (denominator_pos c)
  constructor <;> intro h <;> nlinarith

theorem strict_failure_iff (c : J → ℚ) {t : J → ℝ} (ht : ∀ j, 0 < t j) :
    monomial (rightMultiplicity c) t < monomial (leftMultiplicity c) t ↔
      (∑ j, (c j : ℝ) * (-Real.log (t j))) < 0 := by
  simpa only [not_le] using not_congr (comparison_iff c ht)

theorem degree_balance (c : J → ℚ) (d : J → ℕ)
    (h : ∑ j, c j * (d j : ℚ) = 0) :
    ∑ j, leftMultiplicity c j * d j = ∑ j, rightMultiplicity c j * d j := by
  have he : (∑ j, (leftMultiplicity c j : ℚ) * d j) -
      (∑ j, (rightMultiplicity c j : ℚ) * d j) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    have hi (j : J) : (leftMultiplicity c j : ℚ) - rightMultiplicity c j =
        (denominator c : ℚ) * c j := by
      rw [← integerCoefficient_rat]
      exact_mod_cast multiplicity_difference c j
    simp_rw [hi, mul_assoc]
    rw [← Finset.mul_sum, h, mul_zero]
  exact_mod_cast sub_eq_zero.mp he

/- Appending identical factors preserves both weak and strict comparisons. -/
omit [DecidableEq J] in
theorem monomial_add (n s : J → ℕ) (t : J → ℝ) :
    monomial (fun j => n j + s j) t = monomial n t * monomial s t := by
  simp only [monomial, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq J] in
theorem common_factors_comparison_iff (a b s : J → ℕ) {t : J → ℝ} (ht : ∀ j, 0 < t j) :
    monomial (fun j => a j + s j) t ≤ monomial (fun j => b j + s j) t ↔
      monomial a t ≤ monomial b t := by
  rw [monomial_add, monomial_add]
  exact mul_le_mul_iff_left₀ (monomial_pos ht s)

omit [DecidableEq J] in
theorem common_factors_strict_iff (a b s : J → ℕ) {t : J → ℝ} (ht : ∀ j, 0 < t j) :
    monomial (fun j => b j + s j) t < monomial (fun j => a j + s j) t ↔
      monomial b t < monomial a t := by
  rw [monomial_add, monomial_add]
  exact mul_lt_mul_iff_left₀ (monomial_pos ht s)

#print axioms comparison_iff
#print axioms degree_balance

end RationalMonomial
end EntropyConesInGraphHomomorphismProfiles


