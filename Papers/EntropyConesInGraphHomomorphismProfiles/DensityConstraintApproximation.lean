import Papers.EntropyConesInGraphHomomorphismProfiles.DensityConstraint
import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventLawBounds

/-! # The explicit one-copy error in the density extra-ray inequality -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω I Ξ : Type} [Fintype Ω] [Fintype I] [Fintype Ξ]
variable {α : I → Type} [∀ i, Fintype (α i)]

def uniformLawLogCollision (X : Ω → ∀ i, α i) (A : Finset I) : ℝ :=
  marginalLogSecondMoment (uniformFiniteWeight Ω) X (fun _ _ => 1) A

def uniformLawFactors (X : Ω → ∀ i, α i) : NonemptySubset I → Ω → ℝ :=
  marginalObservationFactor (uniformFiniteWeight Ω) X (fun _ _ => 1)

/-- The entropy-side expression for the density extra ray. In the graph
application the auxiliary alphabet is the tuple of nonroot vertex images. -/
def uniformLawDensityExcess (X : Ω → ∀ i, α i) (_Y : Ω → Ξ) : ℝ :=
  Real.log (Fintype.card Ξ) - Real.log (Fintype.card Ω) -
    ∑ i, (uniformLawLogCollision X Finset.univ - uniformLawLogCollision X (Finset.univ.erase i))

/-- The source's prelimit inequality with its explicit constant. Its proof
uses the actual common conditional law, not a limiting entropy-cone witness. -/
theorem uniformLaw_densityExcess_approx [Nonempty Ω]
    (hI : 0 < Fintype.card I) (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hXY : Function.Injective (fun x => (restrictObservation X Finset.univ x, Y x)))
    (hind : HasConditionallyIndependentCoordinates (uniformFiniteWeight Ω) X Y) :
    0 ≤ uniformLawDensityExcess X Y +
      (Fintype.card I : ℝ) * momentPenaltyU (uniformFiniteWeight Ω) (uniformLawFactors X) +
      (3 * (Fintype.card I : ℝ) / 2) * momentPenaltyV (uniformFiniteWeight Ω) (uniformLawFactors X) +
      (Fintype.card I : ℝ) *
        (commonEntropyConstant (Fintype.card (NonemptySubset I)) + 3 * Real.log 8) := by
  let w := uniformFiniteWeight Ω
  let U := momentPenaltyU w (uniformLawFactors X)
  let V := momentPenaltyV w (uniformLawFactors X)
  let Δ := momentGap w (uniformLawFactors X)
  let c := commonEntropyConstant (Fintype.card (NonemptySubset I))
  have hw (x : Ω) : 0 ≤ w x := (uniformFiniteWeight_pos x).le
  obtain ⟨E, hE, hπ, hb⟩ := common_conditioned_entropyVector_bounds hw uniformFiniteWeight_sum X hI
  have hlast := uniformLaw_lastIncrement_bound hI X Y hXY hind hE
  have hsum : (∑ i, (entropyVector (conditionedWeight w E) X Finset.univ -
      entropyVector (conditionedWeight w E) X (Finset.univ.erase i))) ≤
      -(∑ i, (uniformLawLogCollision X Finset.univ - uniformLawLogCollision X (Finset.univ.erase i))) +
        (Fintype.card I : ℝ) * (U + V + c + 2 * Real.log 8) := by
    calc
      _ ≤ ∑ i, (-(uniformLawLogCollision X Finset.univ - uniformLawLogCollision X (Finset.univ.erase i)) +
          (U + V + c + 2 * Real.log 8)) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := (hb Finset.univ).2
        have h2 := (hb (Finset.univ.erase i)).1
        change _ ≤ -uniformLawLogCollision X Finset.univ + U + c at h1
        change -uniformLawLogCollision X (Finset.univ.erase i) - V - 2 * Real.log 8 ≤ _ at h2
        linarith
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
  have hπmul := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have hV : V = 2 * Δ := rfl
  change 0 ≤ uniformLawDensityExcess X Y + (Fintype.card I : ℝ) * U +
    (3 * (Fintype.card I : ℝ) / 2) * V + (Fintype.card I : ℝ) * (c + 3 * Real.log 8)
  unfold uniformLawDensityExcess
  change -Real.log (finiteMass w E) ≤ Δ + Real.log 8 at hπ
  change (Fintype.card I : ℝ) * (-Real.log (finiteMass w E)) ≤
    (Fintype.card I : ℝ) * (Δ + Real.log 8) at hπmul
  nlinarith

#print axioms uniformLaw_densityExcess_approx

end

end EntropyConesInGraphHomomorphismProfiles


