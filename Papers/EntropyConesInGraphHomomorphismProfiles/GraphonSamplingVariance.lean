import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonSamplingMoments

/-! # Vanishing mean-square error of finite graph sampling -/

open scoped BigOperators Classical
open Filter Topology

namespace EntropyConesInGraphHomomorphismProfiles
namespace GraphonSampling

noncomputable section

local instance (priority := high) GraphonSamplingVarianceFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := high) graphonVarianceEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

private theorem expectation_centered_sq {Ω : Type*} [Fintype Ω]
    (w a : Ω → ℝ) (hw : ∑ x, w x = 1) (t : ℝ) :
    finiteExpectation w (fun x => (a x - t) ^ 2) =
      finiteExpectation w (fun x => a x ^ 2) - 2 * t * finiteExpectation w a + t ^ 2 := by
  have he : (fun x => (a x - t) ^ 2) =
      (fun x => (a x ^ 2 + (-2 * t) * a x) + t ^ 2) := by
    funext x
    ring
  rw [he, finiteExpectation_add, finiteExpectation_add, finiteExpectation_const_mul,
    finiteExpectation_const w hw]
  ring

variable {U V : Type*} [Fintype U] [Fintype V]

theorem variance_injectiveHomDensity_le (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W)
      (fun b : Bits V => (injectiveHomDensity H (graph b) - W.homDensity H) ^ 2) ≤
      embeddingFraction U V ^ 2 - embeddingFraction (U ⊕ U) V +
        W.homDensity H ^ 2 *
          (embeddingFraction (U ⊕ U) V - 2 * embeddingFraction U V + 1) := by
  rw [expectation_centered_sq _ _ (weight_sum W), mean_injectiveHomDensity]
  have h := secondMoment_injectiveHomDensity_le (V := V) W H
  nlinarith

omit [Fintype V] in
theorem tendsto_variance_injectiveHomDensity (W : Graphon) (H : SimpleGraph U) :
    Tendsto (fun n : ℕ => finiteExpectation (weight W)
      (fun b : Bits (Fin (n + 1)) =>
        (injectiveHomDensity H (graph b) - W.homDensity H) ^ 2)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => finiteExpectation_nonneg (Ω := Bits (Fin (n + 1))) (weight_nonneg W)
      (fun b => sq_nonneg (injectiveHomDensity H (graph b) - W.homDensity H)))
    (fun n => variance_injectiveHomDensity_le (V := Fin (n + 1)) W H)
  have ha := tendsto_embeddingFraction U
  have hb := tendsto_embeddingFraction (U ⊕ U)
  have ht : Tendsto (fun n : ℕ =>
      embeddingFraction U (Fin (n + 1)) ^ 2 - embeddingFraction (U ⊕ U) (Fin (n + 1)) +
        W.homDensity H ^ 2 *
          (embeddingFraction (U ⊕ U) (Fin (n + 1)) -
            2 * embeddingFraction U (Fin (n + 1)) + 1)) atTop
      (𝓝 (1 ^ 2 - 1 + W.homDensity H ^ 2 * (1 - 2 * 1 + 1))) :=
    ((ha.pow 2).sub hb).add
      (tendsto_const_nhds.mul ((hb.sub (tendsto_const_nhds.mul ha)).add tendsto_const_nhds))
  convert ht using 1
  norm_num

theorem variance_homDensity_le [Nonempty V] (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W)
      (fun b : Bits V => (homDensity H (graph b) - W.homDensity H) ^ 2) ≤
      2 * finiteExpectation (weight W)
        (fun b : Bits V => (injectiveHomDensity H (graph b) - W.homDensity H) ^ 2) +
          2 * (1 - embeddingFraction U V) ^ 2 := by
  have hp (b : Bits V) : (homDensity H (graph b) - W.homDensity H) ^ 2 ≤
      2 * (injectiveHomDensity H (graph b) - W.homDensity H) ^ 2 +
        2 * (1 - embeddingFraction U V) ^ 2 := by
    have hd := homDensity_sub_injective_bounds H (graph b)
    have he : 0 ≤ 1 - embeddingFraction U V := sub_nonneg.mpr (embeddingFraction_le_one (U := U) (V := V))
    have hs : (homDensity H (graph b) - injectiveHomDensity H (graph b)) ^ 2 ≤
        (1 - embeddingFraction U V) ^ 2 := (sq_le_sq₀ hd.1 he).mpr hd.2
    nlinarith [sq_nonneg (homDensity H (graph b) - injectiveHomDensity H (graph b) -
      (injectiveHomDensity H (graph b) - W.homDensity H))]
  have h := finiteExpectation_mono (weight_nonneg W) hp
  rw [finiteExpectation_add, finiteExpectation_const_mul,
    finiteExpectation_const _ (weight_sum W)] at h
  exact h

omit [Fintype V] in
theorem tendsto_variance_homDensity (W : Graphon) (H : SimpleGraph U) :
    Tendsto (fun n : ℕ => finiteExpectation (weight W)
      (fun b : Bits (Fin (n + 1)) =>
        (homDensity H (graph b) - W.homDensity H) ^ 2)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => finiteExpectation_nonneg (Ω := Bits (Fin (n + 1))) (weight_nonneg W)
      (fun b => sq_nonneg (homDensity H (graph b) - W.homDensity H)))
    (fun n => variance_homDensity_le (V := Fin (n + 1)) W H)
  have ht := ((tendsto_variance_injectiveHomDensity W H).const_mul 2).add
    ((((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_embeddingFraction U)).pow 2).const_mul 2)
  convert ht using 1
  norm_num

#print axioms tendsto_variance_homDensity

end
end GraphonSampling
end EntropyConesInGraphHomomorphismProfiles





