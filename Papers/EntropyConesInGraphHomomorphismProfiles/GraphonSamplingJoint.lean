import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonSampling
import Papers.EntropyConesInGraphHomomorphismProfiles.ProductSamplingDisjoint

/-! # Joint homomorphism indicators on disjoint vertex images -/

open MeasureTheory
open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonJointEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U T V : Type*} [Fintype U] [Fintype T] [Fintype V]

def homIndicator (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) : ℝ :=
  if ∀ u v, H.Adj u v → (graph b).Adj (f u) (f v) then 1 else 0

omit [Fintype V] in
theorem homIndicator_nonneg (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    0 ≤ homIndicator H f b := by
  unfold homIndicator
  split_ifs <;> norm_num

omit [Fintype V] in
theorem homIndicator_le_one (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    homIndicator H f b ≤ 1 := by
  unfold homIndicator
  split_ifs <;> norm_num

omit [Fintype V] in
theorem requiredEdges_disjoint (H : SimpleGraph U) (L : SimpleGraph T)
    (f : U ↪ V) (g : T ↪ V) (hd : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (requiredEdges H f) (requiredEdges L g) := by
  apply Finset.disjoint_left.mpr
  intro z hz₁ hz₂
  obtain ⟨a, _, haz⟩ := Finset.mem_map.mp hz₁
  obtain ⟨b, _, hbz⟩ := Finset.mem_map.mp hz₂
  have he : Sym2.map f a.1 = Sym2.map g b.1 := congrArg Subtype.val (haz.trans hbz.symm)
  have hm : f a.1.out.1 ∈ Sym2.map g b.1 := by
    rw [← he]
    exact Sym2.mem_map.mpr ⟨a.1.out.1, Sym2.out_fst_mem a.1, rfl⟩
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hm
  exact hd.le_bot ⟨⟨a.1.out.1, rfl⟩, ⟨v, hv⟩⟩

omit [Fintype V] in
theorem prod_required_eq_edgeProduct (W : Graphon) (H : SimpleGraph U) (f : U ↪ V)
    (x : V → unitInterval) :
    (∏ e ∈ requiredEdges H f, edgeProbability W x e) = W.edgeProduct H (fun u => x (f u)) := by
  simp only [requiredEdges, Finset.prod_map, edgeProbability, homEdgeEmbedding,
    Function.Embedding.coeFn_mk, edgeValue_map]
  exact Finset.prod_set_coe H.edgeSet

/-- Once the vertices are fixed, disjoint vertex images use disjoint edge coins. -/
theorem conditional_hom_joint_probability (W : Graphon) (H : SimpleGraph U) (L : SimpleGraph T)
    (f : U ↪ V) (g : T ↪ V) (hd : Disjoint (Set.range f) (Set.range g))
    (x : V → unitInterval) :
    finiteExpectation (bernoulliProductWeight (edgeProbability W x))
      (fun b => homIndicator H f b * homIndicator L g b) =
        W.edgeProduct H (fun u => x (f u)) * W.edgeProduct L (fun v => x (g v)) := by
  have hev : (fun b : Bits V => homIndicator H f b * homIndicator L g b) =
      (fun b => if ∀ e ∈ requiredEdges H f ∪ requiredEdges L g, b e = true then 1 else 0) := by
    funext b
    have hi : (∀ e ∈ requiredEdges H f ∪ requiredEdges L g, b e = true) ↔
        (∀ u v, H.Adj u v → (graph b).Adj (f u) (f v)) ∧
        (∀ u v, L.Adj u v → (graph b).Adj (g u) (g v)) := by
      rw [Finset.forall_mem_union, ← hom_iff_all_required, ← hom_iff_all_required]
    unfold homIndicator
    split_ifs <;> simp_all
  rw [hev]
  calc
    _ = ∏ e ∈ requiredEdges H f ∪ requiredEdges L g, edgeProbability W x e :=
      bernoulliProduct_all_true (edgeProbability W x) _
    _ = _ := by
      rw [Finset.prod_union (requiredEdges_disjoint H L f g hd),
        prod_required_eq_edgeProduct, prod_required_eq_edgeProduct]

/-- Genuine independence of the two sampled homomorphism events. -/
theorem disjoint_hom_joint_probability (W : Graphon) (H : SimpleGraph U) (L : SimpleGraph T)
    (f : U ↪ V) (g : T ↪ V) (hd : Disjoint (Set.range f) (Set.range g)) :
    finiteExpectation (weight W) (fun b => homIndicator H f b * homIndicator L g b) =
      W.homDensity H * W.homDensity L := by
  rw [expectation_eq_integral]
  simp_rw [conditional_hom_joint_probability W H L f g hd]
  exact sampling_integral_mul_disjoint volume f g hd (W.edgeProduct H) (W.edgeProduct L)
    (W.edgeProduct_integrable H) (W.edgeProduct_integrable L)

#print axioms requiredEdges_disjoint
#print axioms disjoint_hom_joint_probability

end

end GraphonSampling
end EntropyConesInGraphHomomorphismProfiles
