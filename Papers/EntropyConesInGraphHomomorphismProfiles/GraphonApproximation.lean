import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonSamplingVariance

/-! # Simultaneous approximation by finite ordinary simple graphs -/

open scoped BigOperators Classical
open Filter Topology

namespace EntropyConesInGraphHomomorphismProfiles
namespace Graphon

noncomputable section

local instance (priority := high) GraphonApproximationFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := high) graphonApproximationEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]

/-- One finite simple host simultaneously approximates all the specified graph
homomorphism densities. Empty source graphs and isolated vertices are allowed. -/
theorem exists_finite_approx (W : Graphon) (F : ∀ i, SimpleGraph (V i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin (n + 1)), ∀ i,
      |EntropyConesInGraphHomomorphismProfiles.homDensity (F i) G - W.homDensity (F i)| < ε := by
  let err (n : ℕ) (b : GraphonSampling.Bits (Fin (n + 1))) : ℝ :=
    ∑ i, (EntropyConesInGraphHomomorphismProfiles.homDensity (F i) (GraphonSampling.graph b) -
      W.homDensity (F i)) ^ 2
  have ht : Tendsto (fun n : ℕ => finiteExpectation (GraphonSampling.weight W) (err n))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ
      (fun i _ => GraphonSampling.tendsto_variance_homDensity W (F i))
    simpa only [err, finiteExpectation_sum, Finset.sum_const_zero] using h
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  have hex : ∃ b : GraphonSampling.Bits (Fin (n + 1)), err n b < ε ^ 2 := by
    by_contra h
    push Not at h
    have hb := finiteExpectation_mono (GraphonSampling.weight_nonneg W) h
    rw [finiteExpectation_const _ (GraphonSampling.weight_sum W)] at hb
    exact (not_le_of_gt hn) hb
  obtain ⟨b, hb⟩ := hex
  refine ⟨n, GraphonSampling.graph b, fun i => ?_⟩
  apply abs_lt_of_sq_lt_sq _ hε.le
  exact (Finset.single_le_sum (fun j _ => sq_nonneg
    (EntropyConesInGraphHomomorphismProfiles.homDensity (F j) (GraphonSampling.graph b) -
      W.homDensity (F j))) (Finset.mem_univ i)).trans_lt hb

/-- A sequence of ordinary finite hosts converging on a prescribed finite family. -/
theorem exists_finite_approx_sequence (W : Graphon) (F : ∀ i, SimpleGraph (V i)) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ j, SimpleGraph (Fin (n j + 1)),
      ∀ i, Tendsto (fun j => EntropyConesInGraphHomomorphismProfiles.homDensity (F i) (G j))
        atTop (𝓝 (W.homDensity (F i))) := by
  have he (j : ℕ) : 0 < (1 : ℝ) / (j + 1) := by positivity
  choose n G hG using fun j : ℕ => W.exists_finite_approx F (1 / (j + 1)) (he j)
  refine ⟨n, G, fun i => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun j => (hG j i).le.trans_eq (by rfl))
  exact tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms exists_finite_approx
#print axioms exists_finite_approx_sequence

end
end Graphon
end EntropyConesInGraphHomomorphismProfiles


