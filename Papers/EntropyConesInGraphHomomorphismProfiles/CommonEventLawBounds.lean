import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventCone

/-! # One common conditional entropy law, including its empty coordinate -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I]
variable {α : I → Type} [∀ i, Fintype (α i)]

omit [Fintype I] in
@[simp] theorem marginalLogSecondMoment_empty (w : Ω → ℝ) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ) : marginalLogSecondMoment w X r ∅ = 0 := by
  have hp (y : ∀ i : (∅ : Finset I), α i.1) : marginalWeight w X ∅ y = 1 := by
    have hx (x : Ω) : restrictObservation X ∅ x = y := Subsingleton.elim _ _
    simpa only [marginalWeight, finitePushforward, hx, if_true] using hwsum
  simp [marginalLogSecondMoment, relativeSecondMoment, hp, productReference]

theorem commonEntropyConstant_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ commonEntropyConstant m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  unfold commonEntropyConstant
  exact add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (sub_nonneg.mpr hmR) (Real.log_nonneg (by linarith)))

/-- The source's actual one-copy conditional law, simultaneously for every
subset, including the empty subset when a deleted coordinate leaves no roots. -/
theorem common_conditioned_entropyVector_bounds {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (hI : 0 < Fintype.card I) :
    let r : ∀ i, α i → ℝ := fun _ _ => 1
    ∃ E : Finset Ω, 0 < finiteMass w E ∧
      -Real.log (finiteMass w E) ≤ momentGap w (marginalObservationFactor w X r) + Real.log 8 ∧
      ∀ A : Finset I,
        -marginalLogSecondMoment w X r A - momentPenaltyV w (marginalObservationFactor w X r) -
            2 * Real.log 8 ≤ entropyVector (conditionedWeight w E) X A ∧
        entropyVector (conditionedWeight w E) X A ≤
          -marginalLogSecondMoment w X r A + momentPenaltyU w (marginalObservationFactor w X r) +
            commonEntropyConstant (Fintype.card (NonemptySubset I)) := by
  let r : ∀ i, α i → ℝ := fun _ _ => 1
  let O := marginalObservations X
  let R := marginalReferences r
  have hR (A : NonemptySubset I) (y : ∀ i : A.1, α i.1) : 0 < R A y :=
    productReference_pos (fun _ _ => by norm_num) A.1 y
  obtain ⟨E, hπ, hE, hb⟩ := common_conditioned_KL_bounds hw hwsum O R hR (nonemptySubset_card_pos hI)
  have hlogπ := Real.log_le_log (by positivity : 0 < Real.exp (-momentGap w (observationFactor w O R)) / 8) hπ
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (8 : ℝ) ≠ 0), Real.log_exp] at hlogπ
  refine ⟨E, hE, by change -Real.log (finiteMass w E) ≤ momentGap w (observationFactor w O R) + Real.log 8; linarith, ?_⟩
  intro A
  by_cases hA : A.Nonempty
  · have hRef : R ⟨A, hA⟩ = (fun _ => 1) := by
      funext y
      simp [R, marginalReferences, productReference, r]
    have hKL : finiteKL (finitePushforward (conditionedWeight w E) (O ⟨A, hA⟩)) (R ⟨A, hA⟩) =
        -entropyVector (conditionedWeight w E) X A := by
      rw [hRef, finiteKL_one]
      rfl
    have hh := hb ⟨A, hA⟩
    rw [hKL] at hh
    change marginalLogSecondMoment w X r A - momentPenaltyU w (marginalObservationFactor w X r) - _ ≤
        -entropyVector (conditionedWeight w E) X A ∧
      -entropyVector (conditionedWeight w E) X A ≤ marginalLogSecondMoment w X r A +
        momentPenaltyV w (marginalObservationFactor w X r) + _ at hh
    constructor <;> linarith [hh.1, hh.2]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    rw [marginalLogSecondMoment_empty w hwsum X r,
      entropyVector_empty _ (conditionedWeight_sum hE) X]
    have hpen := marginalMoment_penalties_nonneg hw hwsum X r (fun _ _ => by norm_num) hI
    have hc := commonEntropyConstant_nonneg (nonemptySubset_card_pos hI)
    have hl8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
    constructor <;> linarith [hpen.1, hpen.2]

#print axioms common_conditioned_entropyVector_bounds

end

end EntropyConesInGraphHomomorphismProfiles

