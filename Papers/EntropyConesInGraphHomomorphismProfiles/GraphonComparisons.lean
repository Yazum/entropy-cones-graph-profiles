import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonApproximation
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonRepresentatives
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteHostGraphon

/-! # Universal nonnegative monomial comparisons: finite hosts and all graphons -/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace Graphon

noncomputable section

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]

/-- Polynomial inequalities extend by simultaneous finite approximation. No
positivity assumption is imposed on the observed densities. -/
theorem monomial_comparison_of_finite (F : ∀ i, SimpleGraph (V i)) (a b : I → ℕ)
    (h : ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      (∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ a i) ≤
        ∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ b i)
    (W : Graphon) :
    (∏ i, W.homDensity (F i) ^ a i) ≤ ∏ i, W.homDensity (F i) ^ b i := by
  obtain ⟨n, G, hG⟩ := W.exists_finite_approx_sequence F
  exact le_of_tendsto_of_tendsto'
    (tendsto_finsetProd Finset.univ (fun i _ => (hG i).pow (a i)))
    (tendsto_finsetProd Finset.univ (fun i _ => (hG i).pow (b i)))
    (fun j => h (Fin (n j + 1)) (G j))

/-- The finite-host convention is nonempty, as in the logarithmic profile cones. -/
theorem monomial_comparison_iff_finite (F : ∀ i, SimpleGraph (V i)) (a b : I → ℕ) :
    (∀ W : Graphon, (∏ i, W.homDensity (F i) ^ a i) ≤ ∏ i, W.homDensity (F i) ^ b i) ↔
      (∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
        (∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ a i) ≤
          ∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ b i) := by
  constructor
  · intro h U _ _ G
    obtain ⟨W, hW⟩ := exists_represents_finite G
    simpa only [hW] using h W
  · intro h W
    exact monomial_comparison_of_finite F a b h W

/-- A.e. symmetry and a.e. range bounds suffice for the forward transfer. -/
theorem kernel_monomial_comparison_of_finite (F : ∀ i, SimpleGraph (V i)) (a b : I → ℕ)
    (h : ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      (∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ a i) ≤
        ∏ i, EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G ^ b i)
    (K : unitInterval → unitInterval → ℝ)
    (hK : MeasureTheory.AEStronglyMeasurable (fun z : unitInterval × unitInterval => K z.1 z.2)
      (MeasureTheory.volume.prod MeasureTheory.volume))
    (hs : ∀ᵐ z ∂MeasureTheory.volume.prod MeasureTheory.volume, K z.1 z.2 = K z.2 z.1)
    (hb : ∀ᵐ z ∂MeasureTheory.volume.prod MeasureTheory.volume, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 1) :
    (∏ i, kernelHomDensity K (F i) ^ a i) ≤ ∏ i, kernelHomDensity K (F i) ^ b i := by
  simpa only [homDensity_ofAE K hK hs hb] using
    monomial_comparison_of_finite F a b h (ofAE K hK)

#print axioms monomial_comparison_iff_finite
#print axioms kernel_monomial_comparison_of_finite

end
end Graphon
end EntropyConesInGraphHomomorphismProfiles
