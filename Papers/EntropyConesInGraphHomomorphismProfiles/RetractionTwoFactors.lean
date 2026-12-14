import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionActivePairs

/-!
# The two-factor probability estimate for a fixed retraction
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*} [Fintype V]

def diagonalFiberEquiv (f : V → V) (hf : ∀ x, f (f x) = f x) :
    (Σ e : {e : FixedPair f // e.val.IsDiag},
      {x : EdgeCoordinate V // pairFiberMap f hf x = e.val}) ≃ WithinEdge f where
  toFun p := ⟨p.2.val, by
    change (pairFiberMap f hf p.2.val).val.IsDiag
    rw [p.2.property]
    exact p.1.property⟩
  invFun x := ⟨⟨pairFiberMap f hf x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv p := by
    obtain ⟨⟨e, he⟩, ⟨x, hx⟩⟩ := p
    cases hx
    rfl
  right_inv _ := rfl

theorem sum_diagonal_fiber_card (f : V → V) (hf : ∀ x, f (f x) = f x) :
    (∑ e : FixedPair f, if e.val.IsDiag then
      Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e} else 0) =
        Nat.card (WithinEdge f) := by
  have h := Nat.card_congr (diagonalFiberEquiv f hf)
  rw [Nat.card_sigma] at h
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : FixedPair f => e.val.IsDiag),
        Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e} :=
      (Finset.sum_filter _ _).symm
    _ = ∑ e : {e : FixedPair f // e.val.IsDiag},
        Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e.val} :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := h

/-- This is the displayed probability bound in the source, with its two
combinatorial exponents kept as actual finite cardinalities. -/
theorem probability_endomorphism_le_two_factors (f : V → V) (hf : ∀ x, f (f x) = f x) :
    probability (IsEndomorphismMap f) ≤
      (1 / 2 : ℝ) ^ Nat.card (WithinEdge f) *
        (3 / 4 : ℝ) ^ Nat.card (ActivePair f hf) := by
  refine (probability_endomorphism_le_fiber_bound f hf).trans_eq ?_
  have hsplit :
      (∏ e : FixedPair f,
        if e.val.IsDiag then
          ((2 : ℝ) ^ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e})⁻¹
        else if 2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e}
          then (3 / 4 : ℝ) else 1) =
      (∏ e : FixedPair f, (1 / 2 : ℝ) ^
        (if e.val.IsDiag then Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e} else 0)) *
      (∏ e : FixedPair f, if ¬e.val.IsDiag ∧
        2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e}
          then (3 / 4 : ℝ) else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e.val.IsDiag
    · simp [he, one_div, inv_pow]
    · simp [he]
  rw [hsplit, Finset.prod_pow_eq_pow_sum, sum_diagonal_fiber_card]
  congr 1
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]
  congr 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

