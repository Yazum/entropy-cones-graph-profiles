import Papers.EntropyConesInGraphHomomorphismProfiles.PermutationInvariantCounting
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteMapSupportCount
import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionProbability
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Probability bounds for nonidentity vertex automorphisms -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

noncomputable section

variable {E V : Type*}

theorem subsetProbability_invariant_le_exp [Fintype E] (σ : Equiv.Perm E) :
    subsetProbability (PermInvariant σ) ≤
      Real.exp (-(Real.log 2) / 2 * (movedCount σ : ℝ)) := by
  have hm := moved_le_twice_cycleDeficit σ
  have hfix : Nat.card {x : E // σ x = x} ≤ Nat.card E :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hcyc := twice_cycleCount_le σ
  have hq : Nat.card (CycleQuotient σ) ≤ Nat.card E := by omega
  have he : subsetProbability (PermInvariant σ) =
      Real.exp (-((Nat.card E - Nat.card (CycleQuotient σ) : ℕ) : ℝ) * Real.log 2) := by
    rw [subsetProbability_invariant, neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hn : Nat.card E = Nat.card (CycleQuotient σ) +
        (Nat.card E - Nat.card (CycleQuotient σ)) := by omega
    rw [hn, pow_add]
    field_simp
    congr 1
    omega
  rw [he]
  apply Real.exp_le_exp.mpr
  have hmR : (movedCount σ : ℝ) ≤
      2 * ((Nat.card E - Nat.card (CycleQuotient σ) : ℕ) : ℝ) := by
    exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_right hmR (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith

def edgeCoordinatePerm (σ : Equiv.Perm V) : Equiv.Perm (EdgeCoordinate V) where
  toFun := edgeCoordinateMap σ.toEmbedding
  invFun := edgeCoordinateMap σ.symm.toEmbedding
  left_inv e := by
    apply Subtype.ext
    change Sym2.map σ.symm (Sym2.map σ e.1) = e.1
    simp [Sym2.map_map]
  right_inv e := by
    apply Subtype.ext
    change Sym2.map σ (Sym2.map σ.symm e.1) = e.1
    simp [Sym2.map_map]

def movedEdgeGraph (σ : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | Sym2.map σ e ≠ e}

theorem movedEdgeGraph_adj (σ : Equiv.Perm V) (x y : V) :
    (movedEdgeGraph σ).Adj x y ↔ s(σ x, σ y) ≠ s(x, y) ∧ x ≠ y := by
  simp [movedEdgeGraph, SimpleGraph.fromEdgeSet_adj]

theorem mem_movedEdgeGraph (σ : Equiv.Perm V) (e : Sym2 V) :
    e ∈ (movedEdgeGraph σ).edgeSet ↔ Sym2.map σ e ≠ e ∧ ¬ e.IsDiag := by
  rw [movedEdgeGraph, SimpleGraph.edgeSet_fromEdgeSet]
  rfl

def movedEdgeEquiv (σ : Equiv.Perm V) :
    (movedEdgeGraph σ).edgeSet ≃ {e : EdgeCoordinate V // edgeCoordinatePerm σ e ≠ e} where
  toFun e := ⟨⟨e.1, ((mem_movedEdgeGraph σ e.1).mp e.2).2⟩,
    fun he => ((mem_movedEdgeGraph σ e.1).mp e.2).1 (congrArg Subtype.val he)⟩
  invFun e := ⟨e.1.1, (mem_movedEdgeGraph σ e.1.1).mpr
    ⟨(fun he => e.2 (Subtype.ext he)), e.1.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

theorem movedEdge_degree_ge [Fintype V] (σ : Equiv.Perm V) (x : V) (hx : σ x ≠ x) :
    Fintype.card V - 2 ≤ (movedEdgeGraph σ).degree x := by
  let S : Finset V := Finset.univ \ {x, σ x}
  have hc : S.card = Fintype.card V - 2 := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Ne.symm hx]
  have hS : S ⊆ (movedEdgeGraph σ).neighborFinset x := by
    intro y hy
    have hyx : y ≠ x := by
      intro he
      exact (Finset.mem_sdiff.mp hy).2 (by simp [he])
    have hys : y ≠ σ x := by
      intro he
      exact (Finset.mem_sdiff.mp hy).2 (by simp [he])
    rw [SimpleGraph.mem_neighborFinset, movedEdgeGraph_adj]
    refine ⟨?_, Ne.symm hyx⟩
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hx h.1
    · exact hys h.1.symm
  exact hc ▸ Finset.card_le_card hS

theorem movedEdge_count_ge [Fintype V] (σ : Equiv.Perm V) :
    movedCount σ * (Nat.card V - 2) ≤ 2 * movedCount (edgeCoordinatePerm σ) := by
  let S : Finset V := Finset.univ.filter fun x => σ x ≠ x
  have hc : S.card = movedCount σ := by
    simp only [S, movedCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hh : movedCount σ * (Nat.card V - 2) ≤ ∑ x, (movedEdgeGraph σ).degree x := by
    calc
      _ = ∑ _x ∈ S, (Fintype.card V - 2) := by simp [hc, Nat.card_eq_fintype_card]
      _ ≤ ∑ x ∈ S, (movedEdgeGraph σ).degree x := Finset.sum_le_sum fun x hx =>
        movedEdge_degree_ge σ x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, (movedEdgeGraph σ).degree x := Finset.sum_le_univ_sum_of_nonneg
        (fun _ => Nat.zero_le _)
  have he : (movedEdgeGraph σ).edgeFinset.card = movedCount (edgeCoordinatePerm σ) := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (movedEdgeEquiv σ)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, he] at hh
  exact hh


theorem perm_endomorphism_iff_invariant [Fintype V] (σ : Equiv.Perm V) (G : SimpleGraph V) :
    IsEndomorphismMap σ G ↔ PermInvariant (edgeCoordinatePerm σ) (graphCodesEquiv V G) := by
  constructor
  · intro h
    let f : G →g G := ⟨σ, fun huv => h _ _ huv⟩
    let he := automorphismOfInjectiveEndomorphism f σ.injective
    rintro ⟨⟨u, v⟩, _⟩
    change G.Adj (σ u) (σ v) ↔ G.Adj u v
    exact he.map_rel_iff (a := u) (b := v)
  · intro h u v huv
    have hne : u ≠ v := by
      intro he
      subst v
      exact G.irrefl huv
    let e : EdgeCoordinate V := ⟨s(u, v), by simpa using hne⟩
    exact (h e).mpr huv

theorem probability_permutation_endomorphism_le_exp [Fintype V] (σ : Equiv.Perm V) :
    probability (IsEndomorphismMap σ) ≤
      Real.exp (-(Real.log 2) / 2 * (movedCount σ : ℝ) * ((Nat.card V : ℝ) / 2 - 1)) := by
  have hP : probability (IsEndomorphismMap σ) =
      subsetProbability (PermInvariant (edgeCoordinatePerm σ)) := by
    rw [probability_eq_subsetProbability]
    congr 1
    funext s
    apply propext
    simpa only [Equiv.apply_symm_apply] using
      perm_endomorphism_iff_invariant σ ((graphCodesEquiv V).symm s)
  rw [hP]
  apply (subsetProbability_invariant_le_exp (edgeCoordinatePerm σ)).trans
  apply Real.exp_le_exp.mpr
  have hc : (movedCount σ : ℝ) * ((Nat.card V - 2 : ℕ) : ℝ) ≤
      2 * (movedCount (edgeCoordinatePerm σ) : ℝ) := by
    exact_mod_cast movedEdge_count_ge σ
  have hn : (Nat.card V : ℝ) ≤ ((Nat.card V - 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show Nat.card V ≤ (Nat.card V - 2) + 2 by omega)
  have hb : (movedCount σ : ℝ) * ((Nat.card V : ℝ) - 2) ≤
      2 * (movedCount (edgeCoordinatePerm σ) : ℝ) := by
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (movedCount σ))).trans hc
  have hh := mul_le_mul_of_nonneg_left hb (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith

abbrev PermutationsMoving (V : Type*) (a : ℕ) :=
  {σ : Equiv.Perm V // movedCount σ = a}

theorem card_permutationsMoving_le [Fintype V] (a : ℕ) :
    Nat.card (PermutationsMoving V a) ≤ Nat.card V ^ (2 * a) := by
  apply le_trans _ (card_mapsMoving_le (V := V) a)
  apply Nat.card_le_card_of_injective
    (fun σ : PermutationsMoving V a => (⟨σ.1, σ.2⟩ : MapsMoving V a))
  intro σ τ h
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (congrArg Subtype.val h)

theorem probability_exists_permutation_moving_le [Fintype V] (a : ℕ) :
    probability (fun G => ∃ σ : PermutationsMoving V a, IsEndomorphismMap σ.1 G) ≤
      (Nat.card V : ℝ) ^ (2 * a) *
        Real.exp (-(Real.log 2) / 2 * (a : ℝ) * ((Nat.card V : ℝ) / 2 - 1)) := by
  let B := Real.exp (-(Real.log 2) / 2 * (a : ℝ) * ((Nat.card V : ℝ) / 2 - 1))
  calc
    _ ≤ ∑ σ : PermutationsMoving V a, probability (IsEndomorphismMap σ.1) :=
      probability_exists_le_sum _
    _ ≤ ∑ _σ : PermutationsMoving V a, B := Finset.sum_le_sum fun σ _ => by
      simpa only [σ.2, B] using probability_permutation_endomorphism_le_exp σ.1
    _ = (Nat.card (PermutationsMoving V a) : ℝ) * B := by
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast card_permutationsMoving_le (V := V) a

end
end UniformRandomGraph

#print axioms UniformRandomGraph.subsetProbability_invariant_le_exp
#print axioms UniformRandomGraph.movedEdge_count_ge
#print axioms UniformRandomGraph.probability_exists_permutation_moving_le

end EntropyConesInGraphHomomorphismProfiles

