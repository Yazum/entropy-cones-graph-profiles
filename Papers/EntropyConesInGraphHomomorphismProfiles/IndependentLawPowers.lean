import Papers.EntropyConesInGraphHomomorphismProfiles.MarginalRelativeEntropy

/-! # Actual independent powers of finite laws and their common-event moments -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := high) (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

/-- The genuine `n`-fold independent law. -/
def powerWeight (w : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) : ℝ := ∏ t, w (x t)

omit [Fintype Ω] in
theorem powerWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (n : ℕ) :
    ∀ x, 0 ≤ powerWeight w n x := fun x => Finset.prod_nonneg fun t _ => hw (x t)

@[simp] theorem sum_powerWeight (w : Ω → ℝ) (n : ℕ) :
    ∑ x, powerWeight w n x = (∑ x, w x) ^ n := by
  change (∑ x : Fin n → Ω, ∏ t, w (x t)) = _
  rw [← Fintype.prod_sum]
  simp

@[simp] theorem finiteExpectation_powerWeight (w f : Ω → ℝ) (n : ℕ) :
    finiteExpectation (powerWeight w n) (fun x => ∏ t, f (x t)) =
      (finiteExpectation w f) ^ n := by
  change (∑ x : Fin n → Ω, (∏ t, w (x t)) * ∏ t, f (x t)) = _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => w x * f x)]
  simp [finiteExpectation]

omit [Fintype Ξ] in
/-- Observing an independent tuple coordinatewise gives the product of the
actual pushforward laws, even with zero atom weights. -/
theorem finitePushforward_powerWeight (w : Ω → ℝ) (X : Ω → Ξ) (n : ℕ)
    (y : Fin n → Ξ) :
    finitePushforward (powerWeight w n) (fun x t => X (x t)) y =
      ∏ t, finitePushforward w X (y t) := by
  unfold finitePushforward
  simp only [powerWeight]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]

variable {α : I → Type*} [∀ i, Fintype (α i)]

/-- Each observation keeps its index; only its value becomes an independent
`n`-tuple. The number of observation indices does not increase. -/
def powerObservation (X : ∀ i, Ω → α i) (n : ℕ) (i : I)
    (x : Fin n → Ω) (t : Fin n) : α i := X i (x t)

def powerReference (r : ∀ i, α i → ℝ) (n : ℕ) (i : I)
    (y : Fin n → α i) : ℝ := ∏ t, r i (y t)

omit [∀ i, Fintype (α i)] in
theorem powerReference_pos {r : ∀ i, α i → ℝ} (hr : ∀ i y, 0 < r i y)
    (n : ℕ) (i : I) (y : Fin n → α i) : 0 < powerReference r n i y :=
  Finset.prod_pos fun t _ => hr i (y t)

@[simp] theorem observationSecondMoment_power (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n : ℕ) (i : I) :
    observationSecondMoment (powerWeight w n) (powerObservation X n) (powerReference r n) i =
      observationSecondMoment w X r i ^ n := by
  unfold observationSecondMoment relativeSecondMoment powerObservation
  simp only [finitePushforward_powerWeight, powerReference,
    ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) y => finitePushforward w (X i) y ^ 2 / r i y)]
  simp

@[simp] theorem observationFactor_power (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n : ℕ) (i : I) (x : Fin n → Ω) :
    observationFactor (powerWeight w n) (powerObservation X n) (powerReference r n) i x =
      ∏ t, observationFactor w X r i (x t) := by
  unfold observationFactor
  rw [observationSecondMoment_power]
  unfold powerObservation
  simp only [finitePushforward_powerWeight, powerReference]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp

/-- Product and expectation commute in the independent power exactly. -/
theorem commonMoment_power [Fintype I] (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n k : ℕ) :
    finiteExpectation (powerWeight w n) (fun x =>
      (∏ i, observationFactor (powerWeight w n) (powerObservation X n)
        (powerReference r n) i x) ^ k) =
      (finiteExpectation w (fun x => (∏ i, observationFactor w X r i x) ^ k)) ^ n := by
  simp only [observationFactor_power]
  conv_lhs => arg 2; ext x; rw [Finset.prod_comm, ← Finset.prod_pow]
  exact finiteExpectation_powerWeight w (fun x => (∏ i, observationFactor w X r i x) ^ k) n

@[simp] theorem momentGap_power [Fintype I] (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentGap (powerWeight w n)
      (observationFactor (powerWeight w n) (powerObservation X n) (powerReference r n)) =
      (n : ℝ) * momentGap w (observationFactor w X r) := by
  have h1 := commonMoment_power w X r n 1
  simp only [pow_one] at h1
  rw [momentGap, h1, commonMoment_power, ← pow_mul, mul_comm n 2, pow_mul,
    ← div_pow, Real.log_pow]
  rfl

@[simp] theorem momentPenaltyU_power [Fintype I] (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentPenaltyU (powerWeight w n)
      (observationFactor (powerWeight w n) (powerObservation X n) (powerReference r n)) =
      (n : ℝ) * momentPenaltyU w (observationFactor w X r) := by
  have h1 := commonMoment_power w X r n 1
  simp only [pow_one] at h1
  rw [momentPenaltyU, momentGap_power, h1, Real.log_pow, momentPenaltyU]
  ring

@[simp] theorem momentPenaltyV_power [Fintype I] (w : Ω → ℝ)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (n : ℕ) :
    momentPenaltyV (powerWeight w n)
      (observationFactor (powerWeight w n) (powerObservation X n) (powerReference r n)) =
      (n : ℝ) * momentPenaltyV w (observationFactor w X r) := by
  rw [momentPenaltyV, momentGap_power, momentPenaltyV]
  ring

/-- Independent copies are grouped into the original coordinate groups. -/
def coordinatePower (X : Ω → ∀ i, α i) (n : ℕ) (x : Fin n → Ω)
    (i : I) (t : Fin n) : α i := X (x t) i

/-- The two finite coordinate orderings describe the same alphabet. -/
def powerMarginalEquiv (A : Finset I) (n : ℕ) :
    (∀ i : A, Fin n → α i.1) ≃ (Fin n → ∀ i : A, α i.1) where
  toFun y t i := y i t
  invFun y i t := y t i
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ i, Fintype (α i)] in
/-- Coordinate product references also commute with the regrouping. -/
theorem productReference_power (r : ∀ i, α i → ℝ) (n : ℕ)
    (A : Finset I) (y : ∀ i : A, Fin n → α i.1) :
    productReference (powerReference r n) A y =
      ∏ t, productReference r A (fun i => y i t) := by
  exact Finset.prod_comm

variable {n : ℕ}

/-- Reordering the coordinates of an arbitrary law on the powered sample
space gives the same actual marginal law. Conditioning is allowed here. -/
theorem pushforward_powerMarginalEquiv (v : (Fin n → Ω) → ℝ)
    (X : Ω → ∀ i, α i) (A : Finset I) (y : ∀ i : A, Fin n → α i.1) :
    finitePushforward v (fun x t => restrictObservation X A (x t))
      (powerMarginalEquiv A n y) =
      marginalWeight v (coordinatePower X n) A y := by
  unfold finitePushforward marginalWeight
  apply Finset.sum_congr rfl
  intro x _
  have heq : (fun t => restrictObservation X A (x t)) = powerMarginalEquiv A n y ↔
      restrictObservation (coordinatePower X n) A x = y := by
    simp only [funext_iff, restrictObservation, coordinatePower, powerMarginalEquiv]
    exact forall_comm
  simp only [heq]
  split_ifs <;> rfl

/-- The actual marginal of the grouped independent copies. -/
theorem marginalWeight_coordinatePower (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (n : ℕ) (A : Finset I) (y : ∀ i : A, Fin n → α i.1) :
    marginalWeight (powerWeight w n) (coordinatePower X n) A y =
      ∏ t, marginalWeight w X A (fun i => y i t) := by
  rw [← pushforward_powerMarginalEquiv]
  exact finitePushforward_powerWeight w (restrictObservation X A) n (powerMarginalEquiv A n y)
/-- Exact divergence invariance under grouping the copies into the original
coordinate groups. This is valid for the common conditional law as well. -/
theorem relativeEntropyVector_coordinatePower (v : (Fin n → Ω) → ℝ)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ) (A : Finset I) :
    relativeEntropyVector v (coordinatePower X n) (powerReference r n) A =
      finiteKL (finitePushforward v (fun x t => restrictObservation X A (x t)))
        (fun y => ∏ t, productReference r A (y t)) := by
  unfold relativeEntropyVector finiteKL
  rw [← (powerMarginalEquiv (α := α) A n).sum_comp
    (fun y => finitePushforward v (fun x t => restrictObservation X A (x t)) y *
      Real.log (finitePushforward v (fun x t => restrictObservation X A (x t)) y /
        (∏ t, productReference r A (y t))))]
  apply Finset.sum_congr rfl
  intro y _
  rw [pushforward_powerMarginalEquiv, productReference_power]
  rfl

/-- Exact Shannon-entropy invariance for the same regrouping. -/
theorem entropyVector_coordinatePower (v : (Fin n → Ω) → ℝ)
    (X : Ω → ∀ i, α i) (A : Finset I) :
    entropyVector v (coordinatePower X n) A =
      finiteEntropy (finitePushforward v (fun x t => restrictObservation X A (x t))) := by
  unfold entropyVector finiteEntropy
  rw [← (powerMarginalEquiv (α := α) A n).sum_comp
    (fun y => Real.negMulLog (finitePushforward v (fun x t => restrictObservation X A (x t)) y))]
  apply Finset.sum_congr rfl
  intro y _
  rw [pushforward_powerMarginalEquiv]
#print axioms commonMoment_power
#print axioms momentPenaltyU_power
#print axioms marginalWeight_coordinatePower
#print axioms relativeEntropyVector_coordinatePower
#print axioms entropyVector_coordinatePower

end

end EntropyConesInGraphHomomorphismProfiles






