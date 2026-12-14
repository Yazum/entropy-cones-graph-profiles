import Papers.EntropyConesInGraphHomomorphismProfiles.DensityConstraintApproximation
import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalLawPowers
import Papers.EntropyConesInGraphHomomorphismProfiles.MarginalLawPowers

/-! # Removing the density extra-ray error by genuine independent powers -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := high) densityConstraintPowersDecidableEqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {Ω I Ξ : Type} [Fintype Ω] [Fintype I] [Fintype Ξ]
variable {α : I → Type} [∀ i, Fintype (α i)]

omit [Fintype I] [∀ i, Fintype (α i)] in
@[simp] theorem powerReference_one (n : ℕ) :
    powerReference (fun (i : I) (_ : α i) => (1 : ℝ)) n = (fun _ _ => 1) := by
  funext i y
  simp [powerReference]

omit [Fintype I] in
@[simp] theorem uniformLawLogCollision_power (X : Ω → ∀ i, α i) (n : ℕ) (A : Finset I) :
    uniformLawLogCollision (coordinatePower X n) A = (n : ℝ) * uniformLawLogCollision X A := by
  unfold uniformLawLogCollision
  simp only [uniformFiniteWeight_power]
  rw [← powerReference_one (α := α) n, marginalLogSecondMoment_power]

@[simp] theorem uniformLawMomentPenaltyU_power (X : Ω → ∀ i, α i) (n : ℕ) :
    momentPenaltyU (uniformFiniteWeight (Fin n → Ω)) (uniformLawFactors (coordinatePower X n)) =
      (n : ℝ) * momentPenaltyU (uniformFiniteWeight Ω) (uniformLawFactors X) := by
  unfold uniformLawFactors
  simp only [uniformFiniteWeight_power]
  rw [← powerReference_one (α := α) n, marginalMomentPenaltyU_power]

@[simp] theorem uniformLawMomentPenaltyV_power (X : Ω → ∀ i, α i) (n : ℕ) :
    momentPenaltyV (uniformFiniteWeight (Fin n → Ω)) (uniformLawFactors (coordinatePower X n)) =
      (n : ℝ) * momentPenaltyV (uniformFiniteWeight Ω) (uniformLawFactors X) := by
  unfold uniformLawFactors
  simp only [uniformFiniteWeight_power]
  rw [← powerReference_one (α := α) n, marginalMomentPenaltyV_power]

@[simp] theorem uniformLawDensityExcess_power (X : Ω → ∀ i, α i) (Y : Ω → Ξ) (n : ℕ) :
    uniformLawDensityExcess (coordinatePower X n) (fun x t => Y (x t)) =
      (n : ℝ) * uniformLawDensityExcess X Y := by
  unfold uniformLawDensityExcess
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    uniformLawLogCollision_power, ← mul_sub, ← Finset.mul_sum]

omit [Fintype Ω] [Fintype Ξ] [∀ i, Fintype (α i)] in
theorem coordinatePower_joint_injective (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hXY : Function.Injective (fun x => (restrictObservation X Finset.univ x, Y x))) (n : ℕ) :
    Function.Injective (fun x : Fin n → Ω =>
      (restrictObservation (coordinatePower X n) Finset.univ x, fun t => Y (x t))) := by
  intro x z hxz
  funext t
  apply hXY
  apply Prod.ext
  · funext i
    exact congrFun (congrFun (congrArg Prod.fst hxz) i) t
  · exact congrFun (congrArg Prod.snd hxz) t

/-- Exact finite-law version of `eq:ellpenalty`. The additive constant is
removed by actual independent copies, preserving both conditional independence
and the original coordinate groups. No graph or entropy inequality is assumed. -/
theorem uniformLaw_densityExcess_nonneg [Nonempty Ω]
    (hI : 0 < Fintype.card I) (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hXY : Function.Injective (fun x => (restrictObservation X Finset.univ x, Y x)))
    (hind : HasConditionallyIndependentCoordinates (uniformFiniteWeight Ω) X Y) :
    0 ≤ uniformLawDensityExcess X Y +
      (Fintype.card I : ℝ) * momentPenaltyU (uniformFiniteWeight Ω) (uniformLawFactors X) +
      (3 * (Fintype.card I : ℝ) / 2) * momentPenaltyV (uniformFiniteWeight Ω) (uniformLawFactors X) := by
  let a := uniformLawDensityExcess X Y +
    (Fintype.card I : ℝ) * momentPenaltyU (uniformFiniteWeight Ω) (uniformLawFactors X) +
    (3 * (Fintype.card I : ℝ) / 2) * momentPenaltyV (uniformFiniteWeight Ω) (uniformLawFactors X)
  let c := (Fintype.card I : ℝ) *
    (commonEntropyConstant (Fintype.card (NonemptySubset I)) + 3 * Real.log 8)
  have hbound (n : ℕ) : 0 ≤ (n : ℝ) * a + c := by
    have hnind := hind.power n
    rw [← uniformFiniteWeight_power n] at hnind
    have hh := uniformLaw_densityExcess_approx hI (coordinatePower X n) (fun x t => Y (x t))
      (coordinatePower_joint_injective X Y hXY n) hnind
    rw [uniformLawDensityExcess_power, uniformLawMomentPenaltyU_power, uniformLawMomentPenaltyV_power] at hh
    dsimp only [a, c]
    nlinarith
  change 0 ≤ a
  by_contra ha
  have hneg : a < 0 := lt_of_not_ge ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (-a))
  have hmul := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
  have hh := hbound n
  nlinarith

#print axioms uniformLawDensityExcess_power
#print axioms uniformLaw_densityExcess_nonneg

end

end EntropyConesInGraphHomomorphismProfiles

