import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteGraphProfiles
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Finite host lists and their nonempty finite tensor products -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

variable {I : Type*} [Nonempty I] {W : I → Type*}

def tensorFamily (G : ∀ i, SimpleGraph (W i)) : SimpleGraph (∀ i, W i) where
  Adj x y := ∀ i, (G i).Adj (x i) (y i)
  symm := by intro x y h i; exact (h i).symm
  loopless := ⟨by
    intro x h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (G i).loopless.irrefl (x i) (h i)⟩

variable {V V' : Type*}

def homTensorFamilyEquiv (F : SimpleGraph V) (G : ∀ i, SimpleGraph (W i)) :
    (F →g tensorFamily G) ≃ ∀ i, F →g G i where
  toFun f i := ⟨fun v => f v i, fun h => f.map_rel h i⟩
  invFun f := ⟨fun v i => f i v, fun h i => (f i).map_rel h⟩
  left_inv f := by ext v i; rfl
  right_inv f := by funext i; ext v; rfl

theorem homCount_tensorFamily [Fintype I] (F : SimpleGraph V) (G : ∀ i, SimpleGraph (W i)) :
    homCount F (tensorFamily G) = ∏ i, homCount F (G i) := by
  unfold homCount
  rw [Nat.card_congr (homTensorFamilyEquiv F G), Nat.card_pi]

theorem homDensity_tensorFamily [Fintype I] (F : SimpleGraph V) (G : ∀ i, SimpleGraph (W i)) :
    homDensity F (tensorFamily G) = ∏ i, homDensity F (G i) := by
  simp only [homDensity, homCount_tensorFamily, Nat.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib, Finset.prod_pow]

theorem homDensity_comparison_tensorFamily [Fintype I]
    (F : SimpleGraph V) (F' : SimpleGraph V') (G : ∀ i, SimpleGraph (W i))
    (hcmp : ∀ i, homDensity F (G i) ≤ homDensity F' (G i)) :
    homDensity F (tensorFamily G) ≤ homDensity F' (tensorFamily G) := by
  rw [homDensity_tensorFamily, homDensity_tensorFamily]
  exact Finset.prod_le_prod (fun i _ => homDensity_nonneg F (G i)) (fun i _ => hcmp i)

noncomputable section

/-- One finite list contains every nonempty simple host of order at most N,
up to ordinary graph isomorphism. N=0 gives the empty list. -/
abbrev FiniteHostTestIndex (N : ℕ) :=
  (n : Fin N) × SimpleGraph (Fin (n.1 + 1))

instance finiteHostTestIndex_fintype (N : ℕ) : Fintype (FiniteHostTestIndex N) :=
  Fintype.ofFinite _

def finiteHostTestGraph {N : ℕ} (i : FiniteHostTestIndex N) :
    SimpleGraph (Fin (i.1.1 + 1)) := i.2

theorem finiteHostTests_cover {N : ℕ} {U : Type} [Fintype U] [Nonempty U]
    (G : SimpleGraph U) (hN : Fintype.card U ≤ N) :
    ∃ i : FiniteHostTestIndex N, Nonempty (G ≃g finiteHostTestGraph i) := by
  have hpos : 0 < Fintype.card U := Fintype.card_pos
  have hc : Fintype.card U = (Fintype.card U - 1) + 1 := by omega
  let n : Fin N := ⟨Fintype.card U - 1, by omega⟩
  exact ⟨⟨n, G.overFin hc⟩, ⟨G.overFinIso hc⟩⟩

theorem finiteHostTests_comparison {N : ℕ}
    (F : SimpleGraph V) (F' : SimpleGraph V')
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity F' (finiteHostTestGraph i))
    {U : Type} [Fintype U] [Nonempty U] (G : SimpleGraph U) (hN : Fintype.card U ≤ N) :
    homDensity F G ≤ homDensity F' G := by
  obtain ⟨i, ⟨e⟩⟩ := finiteHostTests_cover G hN
  rw [homDensity_host_iso F G _ e, homDensity_host_iso F' G _ e]
  exact htests i

/-- The tensor factors may have different finite vertex types and may repeat. -/
theorem finiteHostTests_tensor_comparison {N : ℕ}
    (F : SimpleGraph V) (F' : SimpleGraph V')
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity F' (finiteHostTestGraph i))
    {S : Type} [Fintype S] [Nonempty S] {U : S → Type}
    [∀ s, Fintype (U s)] [∀ s, Nonempty (U s)]
    (G : ∀ s, SimpleGraph (U s)) (hN : ∀ s, Fintype.card (U s) ≤ N) :
    homDensity F (tensorFamily G) ≤ homDensity F' (tensorFamily G) :=
  homDensity_comparison_tensorFamily F F' G
    (fun s => finiteHostTests_comparison F F' htests (G s) (hN s))

end

#print axioms homDensity_tensorFamily
#print axioms finiteHostTests_cover
#print axioms finiteHostTests_tensor_comparison

end EntropyConesInGraphHomomorphismProfiles

