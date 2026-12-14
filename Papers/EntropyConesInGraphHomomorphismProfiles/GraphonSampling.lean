import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonDefinitions
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonSamplingWeights
import Papers.EntropyConesInGraphHomomorphismProfiles.RandomGraphCounting

/-! # A real finite law on ordinary graphs sampled from an arbitrary graphon -/

open MeasureTheory
open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonSamplingEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U V : Type*}

abbrev Bits (V : Type*) := UniformRandomGraph.EdgeCoordinate V → Bool

/-- Every sample is an ordinary unweighted simple graph. -/
def graph (b : Bits V) : SimpleGraph V :=
  (UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}

@[simp] theorem graph_edge (b : Bits V) (e : UniformRandomGraph.EdgeCoordinate V) :
    e.1 ∈ (graph b).edgeSet ↔ b e = true := by
  change e ∈ UniformRandomGraph.graphCodesEquiv V
    ((UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}) ↔ b e = true
  rw [Equiv.apply_symm_apply]
  rfl

def edgeProbability (W : Graphon) (x : V → unitInterval)
    (e : UniformRandomGraph.EdgeCoordinate V) : ℝ := W.edgeValue x e.1

variable [Fintype V]

theorem edgeProbability_aestronglyMeasurable (W : Graphon)
    (e : UniformRandomGraph.EdgeCoordinate V) :
    AEStronglyMeasurable (fun x : V → unitInterval => edgeProbability W x e)
      (Measure.pi (fun _ : V => volume)) := by
  exact W.edgeValue_aestronglyMeasurable ⊤ e.1 (by
    rw [SimpleGraph.edgeSet_top]
    exact e.2)

theorem weight_aestronglyMeasurable (W : Graphon) (b : Bits V) :
    AEStronglyMeasurable (fun x : V → unitInterval =>
      bernoulliProductWeight (edgeProbability W x) b) (Measure.pi (fun _ : V => volume)) := by
  apply Finset.univ.aestronglyMeasurable_fun_prod
  intro e _
  unfold bernoulliWeight
  by_cases hb : b e = true
  · simpa only [hb, if_true] using edgeProbability_aestronglyMeasurable W e
  · simpa only [hb, if_false] using
      aestronglyMeasurable_const.sub (edgeProbability_aestronglyMeasurable W e)

theorem weight_integrable (W : Graphon) (b : Bits V) :
    Integrable (fun x : V → unitInterval => bernoulliProductWeight (edgeProbability W x) b)
      (Measure.pi (fun _ : V => volume)) := by
  apply (integrable_const (1 : ℝ)).mono' (weight_aestronglyMeasurable W b)
  filter_upwards [] with x
  change ‖bernoulliProductWeight (fun e : UniformRandomGraph.EdgeCoordinate V => W.edgeValue x e.1) b‖ ≤ 1
  have hn := bernoulliProductWeight_nonneg
    (fun e => W.edgeValue_nonneg x e.1) (fun e => W.edgeValue_le_one x e.1) b
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using bernoulliProductWeight_le_one
    (fun e => W.edgeValue_nonneg x e.1) (fun e => W.edgeValue_le_one x e.1) b

/-- Integrating the conditional Bernoulli weights gives an actual finite law. -/
def weight (W : Graphon) (b : Bits V) : ℝ :=
  ∫ x : V → unitInterval, bernoulliProductWeight (edgeProbability W x) b
    ∂Measure.pi (fun _ : V => volume)

theorem weight_nonneg (W : Graphon) (b : Bits V) : 0 ≤ weight W b := by
  apply integral_nonneg
  intro x
  exact bernoulliProductWeight_nonneg
    (fun e => W.edgeValue_nonneg x e.1) (fun e => W.edgeValue_le_one x e.1) b

@[simp] theorem weight_sum (W : Graphon) : ∑ b : Bits V, weight W b = 1 := by
  unfold weight
  rw [← integral_finsetSum _ (fun b _ => weight_integrable W b)]
  have hs : (fun x : V → unitInterval => ∑ b : Bits V, bernoulliProductWeight (edgeProbability W x) b) = (fun _ => (1 : ℝ)) := funext (fun x => sum_bernoulliProductWeight (edgeProbability W x))
  rw [hs]
  simp

theorem expectation_eq_integral (W : Graphon) (f : Bits V → ℝ) :
    finiteExpectation (weight W) f =
      ∫ x : V → unitInterval, finiteExpectation (bernoulliProductWeight (edgeProbability W x)) f
        ∂Measure.pi (fun _ : V => volume) := by
  unfold finiteExpectation weight
  simp_rw [← integral_mul_const]
  rw [integral_finsetSum _ (fun b _ => (weight_integrable W b).mul_const (f b))]

variable [Fintype U]

/-- An injective vertex assignment sends different source edges to different
potential edges, including when the source has isolates or no edges. -/
def homEdgeEmbedding (H : SimpleGraph U) (f : U ↪ V) : H.edgeSet ↪ UniformRandomGraph.EdgeCoordinate V where
  toFun e := ⟨Sym2.map f e.1,
    (Sym2.isDiag_map f.injective).not.mpr (H.not_isDiag_of_mem_edgeSet e.2)⟩
  inj' _ _ h := Subtype.ext (f.sym2Map.injective (congrArg Subtype.val h))

def requiredEdges (H : SimpleGraph U) (f : U ↪ V) : Finset (UniformRandomGraph.EdgeCoordinate V) :=
  Finset.univ.map (homEdgeEmbedding H f)

omit [Fintype V] in
theorem hom_iff_all_required (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    (∀ u v, H.Adj u v → (graph b).Adj (f u) (f v)) ↔
      ∀ e ∈ requiredEdges H f, b e = true := by
  constructor
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    rcases a with ⟨a, ha⟩
    induction a using Sym2.inductionOn with
    | hf u v =>
      have ht := h u v ha
      exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), ha⟩)).mp ht
  · intro h u v huv
    have he := h (homEdgeEmbedding H f ⟨s(u, v), huv⟩)
      (Finset.mem_map.mpr ⟨⟨s(u, v), huv⟩, Finset.mem_univ _, rfl⟩)
    exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), huv⟩)).mpr he

omit [Fintype V] [Fintype U] in
theorem edgeValue_map (W : Graphon) (x : V → unitInterval) (f : U → V) (e : Sym2 U) :
    W.edgeValue x (Sym2.map f e) = W.edgeValue (fun u => x (f u)) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Conditional edge sampling gives the correct graphon edge product for
any injective vertex assignment. -/
theorem conditional_hom_probability (W : Graphon) (H : SimpleGraph U) (f : U ↪ V)
    (x : V → unitInterval) :
    finiteExpectation (bernoulliProductWeight (edgeProbability W x))
      (fun b => if ∀ u v, H.Adj u v → (graph b).Adj (f u) (f v) then 1 else 0) =
        W.edgeProduct H (fun u => x (f u)) := by
  have hev : (fun b : Bits V => if ∀ u v, H.Adj u v → (graph b).Adj (f u) (f v) then (1 : ℝ) else 0) =
      (fun b => if ∀ e ∈ requiredEdges H f, b e = true then 1 else 0) := by
    funext b
    split_ifs with h h' h'
    · rfl
    · exact False.elim (h' ((hom_iff_all_required H f b).mp h))
    · exact False.elim (h ((hom_iff_all_required H f b).mpr h'))
    · rfl
  rw [hev]
  calc
    _ = ∏ e ∈ requiredEdges H f, edgeProbability W x e :=
      bernoulliProduct_all_true (edgeProbability W x) (requiredEdges H f)
    _ = _ := by
      simp only [requiredEdges, Finset.prod_map, edgeProbability, homEdgeEmbedding,
        Function.Embedding.coeFn_mk, edgeValue_map]
      exact Finset.prod_set_coe H.edgeSet

/-- The expected injective homomorphism indicator is the genuine graphon density. -/
theorem injective_hom_probability (W : Graphon) (H : SimpleGraph U) (f : U ↪ V) :
    finiteExpectation (weight W)
      (fun b => if ∀ u v, H.Adj u v → (graph b).Adj (f u) (f v) then 1 else 0) =
        W.homDensity H := by
  rw [expectation_eq_integral]
  simp_rw [conditional_hom_probability]
  exact sampling_integral_injection volume f (W.edgeProduct H) (W.edgeProduct_aestronglyMeasurable H)

#print axioms weight_sum
#print axioms injective_hom_probability

end

end GraphonSampling
end EntropyConesInGraphHomomorphismProfiles
