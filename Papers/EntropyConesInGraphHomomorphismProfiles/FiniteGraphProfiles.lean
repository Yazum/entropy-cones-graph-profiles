import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity

/-!
# Homomorphism counts and densities of finite ordinary graphs

The count is the cardinality of Mathlib's graph-homomorphism type. The
density divides by the number of all vertex assignments. This file uses
unweighted loop-free hosts and treats the empty source and empty host
explicitly. The host tensor product requires adjacency in both coordinates.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {V V' W W' U : Type*}

/-- The number of graph homomorphisms; used below for finite vertex types. -/
noncomputable def homCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F →g G)

/-- The fraction of all vertex assignments that are homomorphisms.
For an empty host this uses real division by zero; its boundary values
are recorded explicitly below. -/
noncomputable def homDensity (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

/-- Graph homomorphisms are exactly adjacency-preserving vertex assignments. -/
def homEquivAssignments (F : SimpleGraph V) (G : SimpleGraph W) :
    (F →g G) ≃ {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)} where
  toFun f := ⟨f, fun _ _ h => f.map_adj h⟩
  invFun f := ⟨f.1, fun h => f.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Finite

variable [Fintype V] [Fintype W]

theorem homCount_eq_card (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = Fintype.card (F →g G) :=
  Nat.card_eq_fintype_card

theorem homCount_pos_iff (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homCount F G ↔ Nonempty (F →g G) := by
  rw [homCount_eq_card]
  exact Fintype.card_pos_iff

theorem homCount_eq_card_filter (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      (Finset.univ.filter (fun f : V → W => ∀ u v, F.Adj u v → G.Adj (f u) (f v))).card := by
  rw [homCount, Nat.card_congr (homEquivAssignments F G), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem homCount_eq_sum (F : SimpleGraph V) (G : SimpleGraph W) :
    (homCount F G : ℝ) =
      ∑ f : V → W, if (∀ u v, F.Adj u v → G.Adj (f u) (f v)) then 1 else 0 := by
  rw [homCount_eq_card_filter, Finset.sum_boole]

theorem homCount_le_card_pow (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G ≤ Nat.card W ^ Nat.card V := by
  calc
    _ ≤ Nat.card (V → W) := Nat.card_le_card_of_injective
      (fun f : F →g G => (f : V → W)) DFunLike.coe_injective
    _ = _ := Nat.card_fun

omit [Fintype V] [Fintype W] in
theorem homDensity_nonneg (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ homDensity F G := by
  unfold homDensity
  positivity

theorem homDensity_le_one (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G ≤ 1 := by
  have hbound : (homCount F G : ℝ) ≤ (Nat.card W : ℝ) ^ Nat.card V := by
    exact_mod_cast homCount_le_card_pow F G
  exact div_le_one_of_le₀ hbound (by positivity)

theorem homDensity_pos_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homDensity F G ↔ Nonempty (F →g G) := by
  have hden : 0 < (Nat.card W : ℝ) ^ Nat.card V :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [homDensity, div_pos_iff_of_pos_right hden, Nat.cast_pos, homCount_pos_iff]

theorem homDensity_eq_zero_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G = 0 ↔ IsEmpty (F →g G) := by
  rw [← not_nonempty_iff, ← homDensity_pos_iff]
  exact ⟨fun h => by rw [h]; exact lt_irrefl 0,
    fun h => le_antisymm (not_lt.mp h) (homDensity_nonneg F G)⟩

end Finite

/-- The empty source has one map, even into the empty host. -/
@[simp] theorem homCount_empty_source [IsEmpty V] (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = 1 := by
  letI : Nonempty (F →g G) := ⟨⟨isEmptyElim, fun {u} => isEmptyElim u⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

@[simp] theorem homDensity_empty_source [IsEmpty V] (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G = 1 := by
  simp [homDensity]

@[simp] theorem homCount_empty_host [Nonempty V] [IsEmpty W]
    (F : SimpleGraph V) (G : SimpleGraph W) : homCount F G = 0 := by
  simp [homCount]

@[simp] theorem homDensity_empty_host [Fintype V] [Nonempty V] [IsEmpty W]
    (F : SimpleGraph V) (G : SimpleGraph W) : homDensity F G = 0 := by
  simp [homDensity]

/-- An edgeless source imposes no restriction on the vertex assignment. -/
def homBotEquiv (G : SimpleGraph W) : ((⊥ : SimpleGraph V) →g G) ≃ (V → W) where
  toFun f := f
  invFun f := ⟨f, fun h => False.elim h⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem homCount_bot [Finite V] (G : SimpleGraph W) :
    homCount (⊥ : SimpleGraph V) G = Nat.card W ^ Nat.card V := by
  rw [homCount, Nat.card_congr (homBotEquiv G), Nat.card_fun]

@[simp] theorem homDensity_bot [Finite V] [Finite W] [Nonempty W] (G : SimpleGraph W) :
    homDensity (⊥ : SimpleGraph V) G = 1 := by
  rw [homDensity, homCount_bot, Nat.cast_pow, div_self]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- Relabeling the source preserves its homomorphism assignments. -/
def homSourceIsoEquiv (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : (F →g G) ≃ (F' →g G) where
  toFun f := f.comp e.symm.toHom
  invFun f := f.comp e.toHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

/-- Relabeling the host preserves its homomorphism assignments. -/
def homHostIsoEquiv (F : SimpleGraph V) (G : SimpleGraph W) (G' : SimpleGraph W')
    (e : G ≃g G') : (F →g G) ≃ (F →g G') where
  toFun f := e.toHom.comp f
  invFun f := e.symm.toHom.comp f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem homCount_source_iso (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : homCount F G = homCount F' G :=
  Nat.card_congr (homSourceIsoEquiv F F' G e)

theorem homCount_host_iso (F : SimpleGraph V) (G : SimpleGraph W) (G' : SimpleGraph W')
    (e : G ≃g G') : homCount F G = homCount F G' :=
  Nat.card_congr (homHostIsoEquiv F G G' e)

theorem homDensity_source_iso (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : homDensity F G = homDensity F' G := by
  simp only [homDensity, homCount_source_iso F F' G e, Nat.card_congr e.toEquiv]

theorem homDensity_host_iso (F : SimpleGraph V) (G : SimpleGraph W) (G' : SimpleGraph W')
    (e : G ≃g G') : homDensity F G = homDensity F G' := by
  simp only [homDensity, homCount_host_iso F G G' e, Nat.card_congr e.toEquiv]

/-- The categorical (tensor) product of two ordinary simple host graphs. -/
def tensorProd (G : SimpleGraph W) (H : SimpleGraph U) : SimpleGraph (W × U) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm _ _ h := ⟨G.symm h.1, H.symm h.2⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

@[simp] theorem tensorProd_adj (G : SimpleGraph W) (H : SimpleGraph U) (x y : W × U) :
    (tensorProd G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

/-- A map into the tensor host is a pair of graph homomorphisms. -/
def homTensorEquiv (F : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph U) :
    (F →g tensorProd G H) ≃ (F →g G) × (F →g H) where
  toFun f := (⟨fun x => (f x).1, fun h => (f.map_adj h).1⟩,
    ⟨fun x => (f x).2, fun h => (f.map_adj h).2⟩)
  invFun f := ⟨fun x => (f.1 x, f.2 x), fun h => ⟨f.1.map_adj h, f.2.map_adj h⟩⟩
  left_inv f := by ext x <;> rfl
  right_inv f := by cases f; rfl

theorem homCount_tensor (F : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph U) :
    homCount F (tensorProd G H) = homCount F G * homCount F H := by
  rw [homCount, Nat.card_congr (homTensorEquiv F G H), Nat.card_prod]
  rfl

theorem homDensity_tensor (F : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph U) :
    homDensity F (tensorProd G H) = homDensity F G * homDensity F H := by
  simp only [homDensity, homCount_tensor, Nat.cast_mul, Nat.card_prod, mul_pow, mul_div_mul_comm]

end EntropyConesInGraphHomomorphismProfiles
