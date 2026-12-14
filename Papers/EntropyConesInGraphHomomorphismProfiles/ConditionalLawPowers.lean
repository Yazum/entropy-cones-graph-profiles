import Papers.EntropyConesInGraphHomomorphismProfiles.IndependentLawPowers
import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalTotalCorrelation

/-! # Independent products and conditional independence under actual powers -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := high) conditionalLawPowersDecidableEqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {J : Type*} [Fintype J]
variable {β γ : J → Type*} [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]

def piWeight (w : ∀ j, β j → ℝ) (x : ∀ j, β j) : ℝ := ∏ j, w j (x j)

omit [∀ j, Fintype (γ j)] in
/-- Actual coordinatewise pushforward of a possibly nonidentical product law. -/
theorem finitePushforward_piWeight (w : ∀ j, β j → ℝ) (X : ∀ j, β j → γ j)
    (y : ∀ j, γ j) :
    finitePushforward (piWeight w) (fun x j => X j (x j)) y =
      ∏ j, finitePushforward (w j) (X j) (y j) := by
  unfold finitePushforward
  simp only [piWeight]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]

@[simp] theorem sum_piWeight (w : ∀ j, β j → ℝ) :
    ∑ x, piWeight w x = ∏ j, ∑ x, w j x := by
  exact (Fintype.prod_sum w).symm

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]
variable {α : I → Type*} [∀ i, Fintype (α i)]

omit [Fintype Ξ] in
/-- Fiber conditioning commutes exactly with independent copies, including
null fibers and zero atom weights. -/
theorem conditionalWeight_power (w : Ω → ℝ) (Y : Ω → Ξ) (n : ℕ) (y : Fin n → Ξ) :
    conditionalWeight (powerWeight w n) (fun x t => Y (x t)) y =
      piWeight (fun t => conditionalWeight w Y (y t)) := by
  funext x
  unfold conditionalWeight piWeight
  rw [finitePushforward_powerWeight]
  simp only [powerWeight, Finset.prod_div_distrib]
  congr 1
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]

/-- Actual grouped marginals for a product of possibly different laws. -/
theorem marginalWeight_piWeight (n : ℕ) (w : Fin n → Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) (y : ∀ i : A, Fin n → α i.1) :
    marginalWeight (piWeight w) (coordinatePower X n) A y =
      ∏ t, marginalWeight (w t) X A (fun i => y i t) := by
  rw [← pushforward_powerMarginalEquiv]
  exact finitePushforward_piWeight w (fun _ => restrictObservation X A) (powerMarginalEquiv A n y)

omit [Fintype Ξ] in
/-- Exact conditional independence persists under independent copies grouped
into the same original coordinate groups. -/
theorem HasConditionallyIndependentCoordinates.power [Fintype I]
    {w : Ω → ℝ} {X : Ω → ∀ i, α i} {Y : Ω → Ξ}
    (hind : HasConditionallyIndependentCoordinates w X Y) (n : ℕ) :
    HasConditionallyIndependentCoordinates (powerWeight w n) (coordinatePower X n)
      (fun x t => Y (x t)) := by
  intro y hy
  have hY (t : Fin n) : finitePushforward w Y (y t) ≠ 0 := by
    rw [finitePushforward_powerWeight] at hy
    exact (Finset.prod_ne_zero_iff.mp hy) t (Finset.mem_univ t)
  funext z
  simp only [conditionalWeight_power]
  rw [marginalWeight_piWeight]
  have ht (t : Fin n) := congrFun (hind (y t) (hY t)) (fun i => z i t)
  simp_rw [ht]
  unfold productReference coordinatePower
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  exact (finitePushforward_piWeight (fun t => conditionalWeight w Y (y t))
    (fun (_ : Fin n) (x : Ω) => X x i.1) (z i)).symm

@[simp] theorem uniformFiniteWeight_power (n : ℕ) :
    uniformFiniteWeight (Fin n → Ω) = powerWeight (uniformFiniteWeight Ω) n := by
  funext x
  simp [uniformFiniteWeight, powerWeight, Nat.cast_pow]

#print axioms conditionalWeight_power
#print axioms HasConditionallyIndependentCoordinates.power

end

end EntropyConesInGraphHomomorphismProfiles




