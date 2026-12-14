import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonApproximation
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonRepresentatives
import Papers.EntropyConesInGraphHomomorphismProfiles.LogProfiles

/-! # Positive graphon profiles lie in the ordinary finite-host density cone -/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace Graphon

noncomputable section

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]

def densityLogVector (W : Graphon) (F : ∀ i, SimpleGraph (V i)) : I → ℝ :=
  fun i => -Real.log (W.homDensity (F i))

/-- Strict positivity is imposed before taking logarithms. The cone itself is
still generated only by ordinary nonempty finite simple graphs. -/
theorem densityLogVector_mem_cone (W : Graphon) (F : ∀ i, SimpleGraph (V i))
    (ht : ∀ i, 0 < W.homDensity (F i)) :
    W.densityLogVector F ∈ densityLogCone F := by
  obtain ⟨n, G, hG⟩ := W.exists_finite_approx_sequence F
  have hpos : ∀ᶠ j in atTop, ∀ i,
      0 < EntropyConesInGraphHomomorphismProfiles.homDensity (F i) (G j) :=
    Filter.eventually_all.mpr fun i => (hG i).eventually (lt_mem_nhds (ht i))
  have hlim : Tendsto
      (fun j => EntropyConesInGraphHomomorphismProfiles.densityLogVector F (G j))
      atTop (𝓝 (W.densityLogVector F)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((Real.continuousAt_log (ht i).ne').tendsto.comp (hG i)).neg
  apply (densityLogCone F).isClosed.mem_of_tendsto hlim
  filter_upwards [hpos] with j hj
  exact EntropyConesInGraphHomomorphismProfiles.densityLogVector_mem_cone F (G j)
    ((positiveProfile_iff_density F (G j)).mpr hj)

/-- The usual almost-everywhere graphon convention has the same cone conclusion. -/
theorem kernelDensityLogVector_mem_cone
    (K : unitInterval → unitInterval → ℝ)
    (hK : MeasureTheory.AEStronglyMeasurable (fun z : unitInterval × unitInterval => K z.1 z.2)
      (MeasureTheory.volume.prod MeasureTheory.volume))
    (hs : ∀ᵐ z ∂MeasureTheory.volume.prod MeasureTheory.volume, K z.1 z.2 = K z.2 z.1)
    (hb : ∀ᵐ z ∂MeasureTheory.volume.prod MeasureTheory.volume, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 1)
    (F : ∀ i, SimpleGraph (V i)) (ht : ∀ i, 0 < kernelHomDensity K (F i)) :
    (fun i => -Real.log (kernelHomDensity K (F i))) ∈ densityLogCone F := by
  have h := (ofAE K hK).densityLogVector_mem_cone F
    (fun i => by simpa only [homDensity_ofAE K hK hs hb] using ht i)
  change (fun i => -Real.log ((ofAE K hK).homDensity (F i))) ∈ densityLogCone F at h
  simpa only [homDensity_ofAE K hK hs hb] using h

#print axioms densityLogVector_mem_cone
#print axioms kernelDensityLogVector_mem_cone

end
end Graphon
end EntropyConesInGraphHomomorphismProfiles

