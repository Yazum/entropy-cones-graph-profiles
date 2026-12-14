import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionProbability
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

/-!
# Fiber combinatorics for a retraction

The vertex fibers are nonempty and partition the entire host vertex set.
Potential edges internal to distinct fibers remain distinct forbidden edge
coordinates. These are the combinatorial inputs to the retraction estimate.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*}

abbrev FixedVertex (f : V → V) := {v : V // f v = v}
abbrev VertexFiber (f : V → V) (r : FixedVertex f) := {v : V // f v = r.val}

def vertexFiberEquiv (f : V → V) (hf : ∀ x, f (f x) = f x) :
    (Σ r : FixedVertex f, VertexFiber f r) ≃ V where
  toFun x := x.2.1
  invFun x := ⟨⟨f x, hf x⟩, ⟨x, rfl⟩⟩
  left_inv x := by
    obtain ⟨⟨r, hr⟩, ⟨x, hx⟩⟩ := x
    cases hx
    rfl
  right_inv _ := rfl

theorem vertexFiber_card_pos [Finite V] (f : V → V) (r : FixedVertex f) :
    0 < Nat.card (VertexFiber f r) := by
  letI : Nonempty (VertexFiber f r) := ⟨⟨r.val, r.property⟩⟩
  exact Nat.card_pos

theorem sum_vertexFiber_card [Fintype V] (f : V → V) (hf : ∀ x, f (f x) = f x) :
    ∑ r : FixedVertex f, Nat.card (VertexFiber f r) = Nat.card V := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (vertexFiberEquiv f hf)

theorem sum_vertexFiber_excess [Fintype V] (f : V → V) (hf : ∀ x, f (f x) = f x) :
    ∑ r : FixedVertex f, (Nat.card (VertexFiber f r) - 1) =
      Nat.card V - Nat.card (FixedVertex f) := by
  rw [Finset.sum_tsub_distrib _ (fun r _ => vertexFiber_card_pos f r),
    sum_vertexFiber_card f hf]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]

abbrev WithinEdge (f : V → V) :=
  {e : EdgeCoordinate V // (Sym2.map f e.val).IsDiag}

theorem map_vertexFiber_pair (f : V → V) (r : FixedVertex f) (e : Sym2 (VertexFiber f r)) :
    Sym2.map f (Sym2.map Subtype.val e) = Sym2.diag r.val := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    change s(f x.val, f y.val) = s(r.val, r.val)
    rw [x.property, y.property]

def withinEdgeMap (f : V → V) :
    (Σ r : FixedVertex f, EdgeCoordinate (VertexFiber f r)) → WithinEdge f
  | ⟨r, e⟩ => ⟨edgeCoordinateMap (Function.Embedding.subtype _) e, by
      change (Sym2.map f (Sym2.map Subtype.val e.val)).IsDiag
      rw [map_vertexFiber_pair]
      rfl⟩

theorem withinEdgeMap_injective (f : V → V) : Function.Injective (withinEdgeMap f) := by
  rintro ⟨r, e⟩ ⟨s, d⟩ h
  have he : Sym2.map Subtype.val e.val = Sym2.map Subtype.val d.val :=
    congrArg (fun x : WithinEdge f => x.val.val) h
  have hr : r = s := by
    apply Subtype.ext
    apply Sym2.diag_injective
    rw [← map_vertexFiber_pair f r e.val, ← map_vertexFiber_pair f s d.val, he]
  subst s
  have hed : e = d := (edgeCoordinateMap (Function.Embedding.subtype _)).injective
    (congrArg Subtype.val h)
  cases hed
  rfl

theorem sum_choose_vertexFiber_le_within [Fintype V] (f : V → V) :
    (∑ r : FixedVertex f, (Nat.card (VertexFiber f r)).choose 2) ≤ Nat.card (WithinEdge f) := by
  have h := Nat.card_le_card_of_injective (withinEdgeMap f) (withinEdgeMap_injective f)
  rw [Nat.card_sigma] at h
  simpa only [card_edgeCoordinate] using h

/-- The Cauchy-Schwarz estimate uses only fibers of size at least two. -/
theorem fiber_excess_sq_le {R : Type*} [Fintype R] (b : R → ℕ)
    (hb : ∀ r, 1 ≤ b r) :
    (((∑ r, (b r - 1) : ℕ) : ℝ)) ^ 2 ≤
      2 * (Nat.card {r : R // 2 ≤ b r} : ℝ) * ∑ r, ((b r).choose 2 : ℝ) := by
  let s : Finset R := Finset.univ.filter (fun r => 2 ≤ b r)
  have hcard : s.card = Nat.card {r : R // 2 ≤ b r} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, s]
  have hsum : ∑ r ∈ s, (b r - 1) = ∑ r, (b r - 1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    have hn : ¬2 ≤ b r := by simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hr
    omega
  have hsumR : (∑ r ∈ s, ((b r - 1 : ℕ) : ℝ)) = ((∑ r, (b r - 1) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hs := sq_sum_le_card_mul_sum_sq
    (s := s) (f := fun r => ((b r - 1 : ℕ) : ℝ))
  rw [hsumR, hcard] at hs
  have hpoint (r : R) :
      ((b r - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((b r).choose 2 : ℝ) := by
    rw [Nat.cast_sub (hb r), Nat.cast_one, Nat.cast_choose_two]
    have hbr : (1 : ℝ) ≤ b r := by exact_mod_cast hb r
    nlinarith
  have hsquares : (∑ r ∈ s, ((b r - 1 : ℕ) : ℝ) ^ 2) ≤
      2 * ∑ r, ((b r).choose 2 : ℝ) := by
    calc
      _ ≤ ∑ r ∈ s, 2 * ((b r).choose 2 : ℝ) :=
        Finset.sum_le_sum (fun r _ => hpoint r)
      _ ≤ ∑ r, 2 * ((b r).choose 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (by intro r _ _; positivity)
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ (Nat.card {r : R // 2 ≤ b r} : ℝ) * ∑ r ∈ s, ((b r - 1 : ℕ) : ℝ) ^ 2 := hs
    _ ≤ (Nat.card {r : R // 2 ≤ b r} : ℝ) * (2 * ∑ r, ((b r).choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsquares (by positivity)
    _ = _ := by ring

abbrev LargeVertexFiber (f : V → V) :=
  {r : FixedVertex f // 2 ≤ Nat.card (VertexFiber f r)}

/-- The source's within-fiber quadratic estimate, without division by the number
of nonsingleton fibers, so all empty and singleton boundary cases remain valid. -/
theorem excess_sq_le_twice_large_fibers_within [Fintype V]
    (f : V → V) (hf : ∀ x, f (f x) = f x) :
    ((Nat.card V - Nat.card (FixedVertex f) : ℕ) : ℝ) ^ 2 ≤
      2 * (Nat.card (LargeVertexFiber f) : ℝ) * (Nat.card (WithinEdge f) : ℝ) := by
  have h := fiber_excess_sq_le (fun r : FixedVertex f => Nat.card (VertexFiber f r))
    (vertexFiber_card_pos f)
  rw [sum_vertexFiber_excess f hf] at h
  have hw : (∑ r : FixedVertex f, ((Nat.card (VertexFiber f r)).choose 2 : ℝ)) ≤
      (Nat.card (WithinEdge f) : ℝ) := by
    exact_mod_cast sum_choose_vertexFiber_le_within f
  exact h.trans (mul_le_mul_of_nonneg_left hw (by positivity))

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

