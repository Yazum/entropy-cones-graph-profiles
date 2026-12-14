import Papers.EntropyConesInGraphHomomorphismProfiles.ProductSamplingMeasure
import Mathlib.Logic.Equiv.Embedding

/-! # Disjoint vertex samples have independent product laws -/

open MeasureTheory

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω I J T : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype T]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem sampling_measurePreserving_disjoint (f : I ↪ T) (g : J ↪ T)
    (hd : Disjoint (Set.range f) (Set.range g)) :
    MeasurePreserving (fun x : T → Ω => ((fun i => x (f i)), (fun j => x (g j))))
      (Measure.pi (fun _ : T => μ))
      ((Measure.pi (fun _ : I => μ)).prod (Measure.pi (fun _ : J => μ))) := by
  let e : I ⊕ J ↪ T := Equiv.sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(f, g), hd⟩
  exact (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => μ)).comp
    (sampling_measurePreserving_injection μ e)

theorem sampling_integral_mul_disjoint (f : I ↪ T) (g : J ↪ T)
    (hd : Disjoint (Set.range f) (Set.range g))
    (F : (I → Ω) → ℝ) (G : (J → Ω) → ℝ)
    (hF : Integrable F (Measure.pi (fun _ : I => μ)))
    (hG : Integrable G (Measure.pi (fun _ : J => μ))) :
    ∫ x : T → Ω, F (fun i => x (f i)) * G (fun j => x (g j)) ∂Measure.pi (fun _ : T => μ) =
      (∫ x : I → Ω, F x ∂Measure.pi (fun _ : I => μ)) *
        ∫ x : J → Ω, G x ∂Measure.pi (fun _ : J => μ) := by
  have hm := sampling_measurePreserving_disjoint μ f g hd
  have hFG := (hF.mul_prod hG).aestronglyMeasurable
  have hh :
      (∫ x : T → Ω, F (fun i => x (f i)) * G (fun j => x (g j)) ∂Measure.pi (fun _ : T => μ)) =
      ∫ z : (I → Ω) × (J → Ω), F z.1 * G z.2
        ∂(Measure.pi (fun _ : I => μ)).prod (Measure.pi (fun _ : J => μ)) := by
    rw [← hm.map_eq] at hFG ⊢
    exact (integral_map hm.measurable.aemeasurable hFG).symm
  rw [hh, integral_prod_mul]

#print axioms sampling_measurePreserving_disjoint
#print axioms sampling_integral_mul_disjoint

end

end EntropyConesInGraphHomomorphismProfiles
