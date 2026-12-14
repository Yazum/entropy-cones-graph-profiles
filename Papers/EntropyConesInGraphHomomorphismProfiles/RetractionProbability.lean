import Papers.EntropyConesInGraphHomomorphismProfiles.BinaryCoordinateCounting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Exact fair-edge probabilities for a fixed retraction

The unordered-pair map of an idempotent vertex map partitions all potential
edges. A diagonal image fiber must be empty. In a nondiagonal image fiber,
selecting any edge forces the distinguished image edge. These disjoint fiber
conditions give the counting product in the proof of Lemma `lem:rigid`.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*}

def IsEndomorphismMap (f : V → V) (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → G.Adj (f u) (f v)

theorem map_mem_edgeSet_of_endomorphism {f : V → V} {G : SimpleGraph V}
    (h : IsEndomorphismMap f G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Sym2.map f e ∈ G.edgeSet := by
  induction e using Sym2.inductionOn with
  | hf u v => exact h u v he

abbrev FixedPair (f : V → V) := {e : Sym2 V // Sym2.map f e = e}

def pairFiberMap (f : V → V) (hf : ∀ x, f (f x) = f x)
    (x : EdgeCoordinate V) : FixedPair f :=
  ⟨Sym2.map f x.val, by
    rw [Sym2.map_map, show f ∘ f = f from funext hf]⟩

def pairRoot (f : V → V) (hf : ∀ x, f (f x) = f x)
    (e : FixedPair f) (he : ¬e.val.IsDiag) :
    {x : EdgeCoordinate V // pairFiberMap f hf x = e} :=
  ⟨⟨e.val, he⟩, Subtype.ext e.property⟩

noncomputable def FiberCondition (f : V → V) (hf : ∀ x, f (f x) = f x)
    (e : FixedPair f) (s : Set {x : EdgeCoordinate V // pairFiberMap f hf x = e}) : Prop :=
  if he : e.val.IsDiag then s = ∅ else RootClosed (pairRoot f hf e he) s

theorem endomorphismMap_iff_fiberConditions (f : V → V) (hf : ∀ x, f (f x) = f x)
    (G : SimpleGraph V) :
    IsEndomorphismMap f G ↔
      ∀ e, FiberCondition f hf e
        (fiberSubsetsEquiv (pairFiberMap f hf) (graphCodesEquiv V G) e) := by
  constructor
  · intro h e
    by_cases he : e.val.IsDiag
    · rw [FiberCondition, dif_pos he]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hm := map_mem_edgeSet_of_endomorphism h hx
      have hxe : Sym2.map f x.val.val = e.val := congrArg Subtype.val x.property
      rw [hxe] at hm
      exact G.not_isDiag_of_mem_edgeSet hm he
    · rw [FiberCondition, dif_neg he]
      intro x hx
      change e.val ∈ G.edgeSet
      have hm := map_mem_edgeSet_of_endomorphism h hx
      have hxe : Sym2.map f x.val.val = e.val := congrArg Subtype.val x.property
      rwa [hxe] at hm
  · intro h u v huv
    let x : EdgeCoordinate V := ⟨s(u, v), G.not_isDiag_of_mem_edgeSet huv⟩
    let e := pairFiberMap f hf x
    have hh := h e
    by_cases he : e.val.IsDiag
    · rw [FiberCondition, dif_pos he] at hh
      have hm : (⟨x, rfl⟩ : {a : EdgeCoordinate V // pairFiberMap f hf a = e}) ∈
          fiberSubsetsEquiv (pairFiberMap f hf) (graphCodesEquiv V G) e := huv
      rw [hh] at hm
      exact hm.elim
    · rw [FiberCondition, dif_neg he] at hh
      exact hh ⟨x, rfl⟩ huv

noncomputable def graphEventSubsetEquiv (P : SimpleGraph V → Prop) :
    {G : SimpleGraph V // P G} ≃
      {s : Set (EdgeCoordinate V) // P ((graphCodesEquiv V).symm s)} where
  toFun G := ⟨graphCodesEquiv V G.val, by simpa only [Equiv.symm_apply_apply] using G.property⟩
  invFun s := ⟨(graphCodesEquiv V).symm s.val, s.property⟩
  left_inv G := Subtype.ext ((graphCodesEquiv V).symm_apply_apply G.val)
  right_inv s := Subtype.ext ((graphCodesEquiv V).apply_symm_apply s.val)

theorem probability_eq_subsetProbability [Finite V] (P : SimpleGraph V → Prop) :
    probability P = subsetProbability (fun s => P ((graphCodesEquiv V).symm s)) := by
  rw [probability, subsetProbability, Nat.card_congr (graphEventSubsetEquiv P),
    card_graphs_eq_pow_coordinates]
  push_cast
  rfl

/-- Exact independent-fiber product for the event that a specified idempotent
vertex map is an endomorphism of a uniformly chosen ordinary simple graph. -/
theorem probability_endomorphism_eq_prod [Fintype V]
    (f : V → V) (hf : ∀ x, f (f x) = f x) :
    probability (IsEndomorphismMap f) =
      ∏ e : FixedPair f,
        if e.val.IsDiag then
          ((2 : ℝ) ^ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e})⁻¹
        else (1 / 2 : ℝ) +
          ((2 : ℝ) ^ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e})⁻¹ := by
  rw [probability_eq_subsetProbability]
  have hevent :
      (fun s => IsEndomorphismMap f ((graphCodesEquiv V).symm s)) =
        (fun s => ∀ e, FiberCondition f hf e (fiberSubsetsEquiv (pairFiberMap f hf) s e)) := by
    funext s
    apply propext
    simpa only [Equiv.apply_symm_apply] using
      endomorphismMap_iff_fiberConditions f hf ((graphCodesEquiv V).symm s)
  rw [hevent, subsetProbability_fibers]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e.val.IsDiag
  · have hc : FiberCondition f hf e = (fun s => s = ∅) := by
      funext s
      exact dif_pos he
    rw [hc, if_pos he, subsetProbability_empty]
  · have hc : FiberCondition f hf e = RootClosed (pairRoot f hf e he) := by
      funext s
      exact dif_neg he
    rw [hc, if_neg he, subsetProbability_rootClosed]

/-- Each nondiagonal fiber with at least two potential edges costs a factor
at most `3/4`; diagonal fibers cost one half for every potential edge. -/
theorem probability_endomorphism_le_fiber_bound [Fintype V]
    (f : V → V) (hf : ∀ x, f (f x) = f x) :
    probability (IsEndomorphismMap f) ≤
      ∏ e : FixedPair f,
        if e.val.IsDiag then
          ((2 : ℝ) ^ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e})⁻¹
        else if 2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e}
          then (3 / 4 : ℝ) else 1 := by
  rw [probability_endomorphism_eq_prod f hf]
  apply Finset.prod_le_prod
  · intro e _
    split_ifs <;> positivity
  · intro e _
    by_cases he : e.val.IsDiag
    · simp only [if_pos he, le_refl]
    · simp only [if_neg he]
      by_cases hc : 2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e}
      · rw [if_pos hc]
        simpa only [subsetProbability_rootClosed] using
          subsetProbability_rootClosed_le_three_quarters (pairRoot f hf e he) hc
      · rw [if_neg hc]
        letI : Nonempty {x : EdgeCoordinate V // pairFiberMap f hf x = e} :=
          ⟨pairRoot f hf e he⟩
        have hpos := Nat.card_pos (α := {x : EdgeCoordinate V // pairFiberMap f hf x = e})
        have hone : Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e} = 1 := by omega
        rw [hone]
        norm_num

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

