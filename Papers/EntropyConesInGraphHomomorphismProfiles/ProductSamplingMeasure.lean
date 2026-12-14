import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Coordinate laws needed for ordinary finite graphon sampling -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Choosing distinct coordinates of a finite iid sample preserves its product law. -/
theorem sampling_measurePreserving_injection (e : I ↪ J) :
    MeasurePreserving (fun x : J → Ω => fun i => x (e i))
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (e i)), ?_⟩
  have hind := (iIndepFun_pi (μ := fun _ : J => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).precomp e.injective
  have hm := iIndepFun.map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable) hind
  simpa only [id_eq, (measurePreserving_eval (fun _ : J => μ) _).map_eq] using hm

omit [Fintype I] in
/-- Two distinct sampled vertices have precisely the product host measure. -/
theorem sampling_measurePreserving_pair (u v : J) (huv : u ≠ v) :
    MeasurePreserving (fun x : J → Ω => (x u, x v))
      (Measure.pi (fun _ : J => μ)) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply u).prodMk (measurable_pi_apply v), ?_⟩
  have hind := (iIndepFun_pi (μ := fun _ : J => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun huv
  have hm := hind.map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable
  simpa only [id_eq, (measurePreserving_eval (fun _ : J => μ) _).map_eq] using hm

/-- Integral transfer for a finite injective choice of sample coordinates. -/
theorem sampling_integral_injection (e : I ↪ J) (f : (I → Ω) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi (fun _ : I => μ))) :
    ∫ x : J → Ω, f (fun i => x (e i)) ∂Measure.pi (fun _ : J => μ) =
      ∫ x : I → Ω, f x ∂Measure.pi (fun _ : I => μ) := by
  have hm := sampling_measurePreserving_injection μ e
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.measurable.aemeasurable hf).symm

#print axioms sampling_measurePreserving_injection
#print axioms sampling_integral_injection

end EntropyConesInGraphHomomorphismProfiles
