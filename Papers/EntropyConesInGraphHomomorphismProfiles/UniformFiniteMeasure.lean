import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # Uniform finite laws as images of the unit interval -/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem integral_uniformOn_univ (f : V → ℝ) :
    ∫ x, f x ∂uniformOn (Set.univ : Set V) = (∑ x, f x) / Fintype.card V := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul]
  simp only [div_mul_eq_mul_div, one_mul, Finset.sum_div]

theorem uniformOn_univ_pi {U : Type*} [Fintype U] :
    Measure.pi (fun _ : U => uniformOn (Set.univ : Set V)) =
      uniformOn (Set.univ : Set (U → V)) := by
  simpa using (uniformOn_pi (f := fun _ : U => (Set.univ : Set V))).symm

theorem integral_pi_uniformOn_univ {U : Type*} [Fintype U] (f : (U → V) → ℝ) :
    ∫ x, f x ∂Measure.pi (fun _ : U => uniformOn (Set.univ : Set V)) =
      (∑ x, f x) / (Fintype.card V : ℝ) ^ Fintype.card U := by
  rw [uniformOn_univ_pi, integral_uniformOn_univ]
  simp only [Fintype.card_fun, Nat.cast_pow]

variable (V) [Nonempty V]

/-- A finite uniform random variable on the standard unit interval. The
standard Borel hypothesis required by Mathlib is automatic for this finite target. -/
def finiteUniformLabel : unitInterval → V :=
  (Measure.exists_measurable_map_eq (uniformOn (Set.univ : Set V))).choose

theorem measurable_finiteUniformLabel : Measurable (finiteUniformLabel V) :=
  (Measure.exists_measurable_map_eq (uniformOn (Set.univ : Set V))).choose_spec.1

theorem measurePreserving_finiteUniformLabel :
    MeasurePreserving (finiteUniformLabel V) volume (uniformOn (Set.univ : Set V)) :=
  ⟨measurable_finiteUniformLabel V,
    (Measure.exists_measurable_map_eq (uniformOn (Set.univ : Set V))).choose_spec.2⟩

#print axioms integral_pi_uniformOn_univ
#print axioms measurePreserving_finiteUniformLabel

end
end EntropyConesInGraphHomomorphismProfiles
