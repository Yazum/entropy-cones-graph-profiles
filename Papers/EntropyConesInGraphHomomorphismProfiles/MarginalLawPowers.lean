import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventCone

/-! # Exact moment scaling after regrouping independent copies -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := high) marginalLawPowersDecidableEqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {Ω I : Type} [Fintype Ω] [Fintype I]
variable {α : I → Type} [∀ i, Fintype (α i)]

omit [Fintype I] in
theorem marginalSecondMoment_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) (A : Finset I) :
    relativeSecondMoment (marginalWeight (powerWeight w n) (coordinatePower X n) A)
        (productReference (powerReference r n) A) =
      relativeSecondMoment (marginalWeight w X A) (productReference r A) ^ n := by
  let F : (∀ i : A, α i.1) → ℝ := fun y => marginalWeight w X A y ^ 2 / productReference r A y
  calc
    _ = ∑ z : ∀ i : A, Fin n → α i.1, ∏ t, F (fun i => z i t) := by
      unfold relativeSecondMoment
      simp only [marginalWeight_coordinatePower, productReference_power,
        ← Finset.prod_pow, ← Finset.prod_div_distrib]
      rfl
    _ = ∑ y : Fin n → ∀ i : A, α i.1, ∏ t, F (y t) :=
      (powerMarginalEquiv (α := α) A n).sum_comp (fun y => ∏ t, F (y t))
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) y => F y)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl

omit [Fintype I] in
theorem marginalLogSecondMoment_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) (A : Finset I) :
    marginalLogSecondMoment (powerWeight w n) (coordinatePower X n) (powerReference r n) A =
      (n : ℝ) * marginalLogSecondMoment w X r A := by
  rw [marginalLogSecondMoment, marginalSecondMoment_power, Real.log_pow]
  rfl

omit [Fintype I] in
theorem marginalObservationFactor_apply (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (A : NonemptySubset I) (x : Ω) :
    marginalObservationFactor w X r A x =
      marginalWeight w X A.1 (restrictObservation X A.1 x) /
        (productReference r A.1 (restrictObservation X A.1 x) *
          relativeSecondMoment (marginalWeight w X A.1) (productReference r A.1)) := rfl

omit [Fintype I] in
theorem marginalObservationFactor_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) (A : NonemptySubset I) (x : Fin n → Ω) :
    marginalObservationFactor (powerWeight w n) (coordinatePower X n) (powerReference r n) A x =
      ∏ t, marginalObservationFactor w X r A (x t) := by
  simp only [marginalObservationFactor_apply, marginalSecondMoment_power,
    marginalWeight_coordinatePower, productReference_power]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp only [restrictObservation, coordinatePower, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The common moments scale multiplicatively without changing the number of
coordinate groups or the collection of nonempty subsets. -/
theorem marginalCommonMoment_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n k : ℕ) :
    finiteExpectation (powerWeight w n) (fun x =>
      (∏ A, marginalObservationFactor (powerWeight w n) (coordinatePower X n) (powerReference r n) A x) ^ k) =
      (finiteExpectation w (fun x => (∏ A, marginalObservationFactor w X r A x) ^ k)) ^ n := by
  simp only [marginalObservationFactor_power]
  conv_lhs => arg 2; ext x; rw [Finset.prod_comm, ← Finset.prod_pow]
  exact finiteExpectation_powerWeight w (fun x => (∏ A, marginalObservationFactor w X r A x) ^ k) n

@[simp] theorem marginalMomentGap_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentGap (powerWeight w n) (marginalObservationFactor (powerWeight w n) (coordinatePower X n) (powerReference r n)) =
      (n : ℝ) * momentGap w (marginalObservationFactor w X r) := by
  have h1 := marginalCommonMoment_power w X r n 1
  simp only [pow_one] at h1
  rw [momentGap, h1, marginalCommonMoment_power, ← pow_mul, mul_comm n 2, pow_mul,
    ← div_pow, Real.log_pow]
  rfl

@[simp] theorem marginalMomentPenaltyU_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentPenaltyU (powerWeight w n) (marginalObservationFactor (powerWeight w n) (coordinatePower X n) (powerReference r n)) =
      (n : ℝ) * momentPenaltyU w (marginalObservationFactor w X r) := by
  have h1 := marginalCommonMoment_power w X r n 1
  simp only [pow_one] at h1
  rw [momentPenaltyU, marginalMomentGap_power, h1, Real.log_pow, momentPenaltyU]
  ring

@[simp] theorem marginalMomentPenaltyV_power (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentPenaltyV (powerWeight w n) (marginalObservationFactor (powerWeight w n) (coordinatePower X n) (powerReference r n)) =
      (n : ℝ) * momentPenaltyV w (marginalObservationFactor w X r) := by
  rw [momentPenaltyV, marginalMomentGap_power, momentPenaltyV]
  ring

#print axioms marginalSecondMoment_power
#print axioms marginalObservationFactor_power
#print axioms marginalMomentPenaltyU_power

end

end EntropyConesInGraphHomomorphismProfiles

