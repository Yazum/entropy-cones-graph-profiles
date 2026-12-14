import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventEntropy

/-! # Uniform finite laws and extension fibers

These are the probability/count bridges used for the uniform law on actual
graph homomorphisms. Fibers may be empty; the source law has nonempty carrier.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

def uniformFiniteWeight (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  fun _ => 1 / (Fintype.card Ω : ℝ)

theorem uniformFiniteWeight_pos [Nonempty Ω] (x : Ω) :
    0 < uniformFiniteWeight Ω x := by
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

@[simp] theorem uniformFiniteWeight_sum [Nonempty Ω] :
    ∑ x, uniformFiniteWeight Ω x = 1 := by
  simp [uniformFiniteWeight, ne_of_gt Fintype.card_pos]

theorem uniformFiniteWeight_entropy [Nonempty Ω] :
    finiteEntropy (uniformFiniteWeight Ω) = Real.log (Fintype.card Ω) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finiteEntropy, uniformFiniteWeight, Real.negMulLog, one_div, Real.log_inv, neg_mul_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

def finiteFiberCount (X : Ω → Ξ) (y : Ξ) : ℕ := Fintype.card {x // X x = y}

omit [Fintype Ξ] in
theorem finiteFiberCount_eq_sum (X : Ω → Ξ) (y : Ξ) :
    (finiteFiberCount X y : ℝ) = ∑ x : Ω, if X x = y then 1 else 0 := by
  simp only [finiteFiberCount, Fintype.card_subtype, Finset.sum_boole]

omit [Fintype Ξ] in
theorem finitePushforward_uniform (X : Ω → Ξ) (y : Ξ) :
    finitePushforward (uniformFiniteWeight Ω) X y =
      (finiteFiberCount X y : ℝ) / Fintype.card Ω := by
  rw [finiteFiberCount_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [uniformFiniteWeight]

theorem finiteFiberCount_sum (X : Ω → Ξ) :
    ∑ y, finiteFiberCount X y = Fintype.card Ω := by
  simpa only [finiteFiberCount, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv X)

omit [Fintype Ξ] in
theorem finiteFiberCount_at_pos (X : Ω → Ξ) (x : Ω) :
    0 < finiteFiberCount X (X x) := by
  letI : Nonempty {y // X y = X x} := ⟨⟨x, rfl⟩⟩
  exact Fintype.card_pos

omit [Fintype Ξ] in
theorem finitePushforward_uniform_at_pos [Nonempty Ω] (X : Ω → Ξ) (x : Ω) :
    0 < finitePushforward (uniformFiniteWeight Ω) X (X x) := by
  rw [finitePushforward_uniform]
  exact div_pos (Nat.cast_pos.mpr (finiteFiberCount_at_pos X x))
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- The sum of squared integer extension counts dominates their sum. -/
theorem finiteFiberCount_sum_sq_ge (X : Ω → Ξ) :
    Fintype.card Ω ≤ ∑ y, (finiteFiberCount X y) ^ 2 := by
  rw [← finiteFiberCount_sum X]
  apply Finset.sum_le_sum
  intro y _
  nlinarith [Nat.zero_le (finiteFiberCount X y)]

end

#print axioms finitePushforward_uniform
#print axioms finiteFiberCount_sum_sq_ge

end EntropyConesInGraphHomomorphismProfiles
