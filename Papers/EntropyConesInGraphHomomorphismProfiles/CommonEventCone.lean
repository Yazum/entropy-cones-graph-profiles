import Papers.EntropyConesInGraphHomomorphismProfiles.IndependentLawPowers
import Papers.EntropyConesInGraphHomomorphismProfiles.ConeLimitBoxes

/-!
# Common-event witnesses in the entropy cones

Every finite-copy witness comes from one common conditional law. Independent
copies are grouped into the original coordinate groups. Only after division by
the copy count and passage to a closed-cone limit are the additive constants
removed; the limiting witness is not asserted to be a one-copy law.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := high) (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {Ω I : Type} [Fintype Ω] [Fintype I]
variable {α : I → Type} [∀ i, Fintype (α i)]

/-- All nonempty-coordinate observations of the same finite sample. -/
def marginalObservations (X : Ω → ∀ i, α i) (A : NonemptySubset I) :
    Ω → (∀ i : A.1, α i.1) := restrictObservation X A.1

def marginalReferences (r : ∀ i, α i → ℝ) (A : NonemptySubset I) :
    (∀ i : A.1, α i.1) → ℝ := productReference r A.1

/-- The source's normalized factors, indexed by precisely the nonempty subsets. -/
def marginalObservationFactor (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) : NonemptySubset I → Ω → ℝ :=
  observationFactor w (marginalObservations X) (marginalReferences r)

def marginalLogSecondMoment (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (r : ∀ i, α i → ℝ) (A : Finset I) : ℝ :=
  Real.log (relativeSecondMoment (marginalWeight w X A) (productReference r A))

theorem nonemptySubset_card_pos (hI : 0 < Fintype.card I) :
    0 < Fintype.card (NonemptySubset I) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
  exact Fintype.card_pos_iff.mpr ⟨⟨{i}, Finset.singleton_nonempty i⟩⟩

/-- Both source moment penalties are nonnegative for the actual marginals. -/
theorem marginalMoment_penalties_nonneg {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ) (hr : ∀ i y, 0 < r i y)
    (hI : 0 < Fintype.card I) :
    0 ≤ momentPenaltyU w (marginalObservationFactor w X r) ∧
      0 ≤ momentPenaltyV w (marginalObservationFactor w X r) := by
  have hrA (A : NonemptySubset I) (y : ∀ i : A.1, α i.1) : 0 < marginalReferences r A y :=
    productReference_pos hr A.1 y
  exact commonMoment_penalties_nonneg hw hwsum _
    (observationFactor_nonneg hw hwsum (marginalObservations X) (marginalReferences r) hrA)
    (observationFactor_expectation hw hwsum (marginalObservations X) (marginalReferences r) hrA)
    (nonemptySubset_card_pos hI)
    (observationProduct_expectation_pos hw hwsum (marginalObservations X) (marginalReferences r) hrA)

/-- For each number of independent copies there is one actual common event
whose conditional relative-entropy vector satisfies all the prelimit bounds.
The reference coordinates need not be normalized in this intermediate lemma. -/
theorem common_conditioned_power_KL_bounds {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ) (hr : ∀ i y, 0 < r i y)
    (hI : 0 < Fintype.card I) (n : ℕ) :
    ∃ E : Finset (Fin n → Ω), 0 < finiteMass (powerWeight w n) E ∧
      ∀ A : NonemptySubset I,
        (n : ℝ) * (marginalLogSecondMoment w X r A.1 -
            momentPenaltyU w (marginalObservationFactor w X r)) -
            commonEntropyConstant (Fintype.card (NonemptySubset I)) ≤
          relativeEntropyVector (conditionedWeight (powerWeight w n) E)
            (coordinatePower X n) (powerReference r n) A.1 ∧
        relativeEntropyVector (conditionedWeight (powerWeight w n) E)
            (coordinatePower X n) (powerReference r n) A.1 ≤
          (n : ℝ) * (marginalLogSecondMoment w X r A.1 +
            momentPenaltyV w (marginalObservationFactor w X r)) + 2 * Real.log 8 := by
  let O := marginalObservations X
  let R := marginalReferences r
  have hR (A : NonemptySubset I) (y : ∀ i : A.1, α i.1) : 0 < R A y :=
    productReference_pos hr A.1 y
  have hpow : ∑ x, powerWeight w n x = 1 := by rw [sum_powerWeight, hwsum, one_pow]
  obtain ⟨E, _, hE, hb⟩ := common_conditioned_KL_bounds (powerWeight_nonneg hw n) hpow
    (powerObservation O n) (powerReference R n) (powerReference_pos hR n)
    (nonemptySubset_card_pos hI)
  refine ⟨E, hE, fun A => ?_⟩
  have hh := hb A
  rw [observationSecondMoment_power, Real.log_pow, momentPenaltyU_power,
    momentPenaltyV_power] at hh
  have hKL := relativeEntropyVector_coordinatePower
    (conditionedWeight (powerWeight w n) E) X r A.1
  change relativeEntropyVector (conditionedWeight (powerWeight w n) E)
      (coordinatePower X n) (powerReference r n) A.1 =
    finiteKL (finitePushforward (conditionedWeight (powerWeight w n) E)
      (powerObservation O n A)) (powerReference R n A) at hKL
  rw [← hKL] at hh
  change (n : ℝ) * marginalLogSecondMoment w X r A.1 -
      (n : ℝ) * momentPenaltyU w (marginalObservationFactor w X r) - _ ≤ _ ∧
    _ ≤ (n : ℝ) * marginalLogSecondMoment w X r A.1 +
      (n : ℝ) * momentPenaltyV w (marginalObservationFactor w X r) + _ at hh
  constructor <;> nlinarith [hh.1, hh.2]

/-- The counting-reference version uses the same genuine independent copies
and one common conditional law for all subset entropies. -/
theorem common_conditioned_power_entropy_bounds {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (hI : 0 < Fintype.card I) (n : ℕ) :
    let r : ∀ i, α i → ℝ := fun _ _ => 1
    ∃ E : Finset (Fin n → Ω), 0 < finiteMass (powerWeight w n) E ∧
      ∀ A : NonemptySubset I,
        (n : ℝ) * (-marginalLogSecondMoment w X r A.1 -
            momentPenaltyV w (marginalObservationFactor w X r)) - 2 * Real.log 8 ≤
          entropyVector (conditionedWeight (powerWeight w n) E) (coordinatePower X n) A.1 ∧
        entropyVector (conditionedWeight (powerWeight w n) E) (coordinatePower X n) A.1 ≤
          (n : ℝ) * (-marginalLogSecondMoment w X r A.1 +
            momentPenaltyU w (marginalObservationFactor w X r)) +
            commonEntropyConstant (Fintype.card (NonemptySubset I)) := by
  let r : ∀ i, α i → ℝ := fun _ _ => 1
  obtain ⟨E, hE, hb⟩ := common_conditioned_power_KL_bounds hw hwsum X r
    (fun _ _ => by norm_num) hI n
  refine ⟨E, hE, fun A => ?_⟩
  have hKL : relativeEntropyVector (conditionedWeight (powerWeight w n) E)
      (coordinatePower X n) (powerReference r n) A.1 =
      -entropyVector (conditionedWeight (powerWeight w n) E) (coordinatePower X n) A.1 := by
    have hRef : productReference (powerReference r n) A.1 = (fun _ => 1) := by
      funext y
      simp [productReference, powerReference, r]
    rw [relativeEntropyVector, hRef, finiteKL_one]
    rfl
  have hh := hb A
  rw [hKL] at hh
  constructor <;> nlinarith [hh.1, hh.2]

private theorem normalize_interval {t l u a b d : ℝ} (ht : 0 < t)
    (hl : t * l - a ≤ d) (hu : d ≤ t * u + b) :
    l - a / t ≤ t⁻¹ * d ∧ t⁻¹ * d ≤ u + b / t := by
  constructor
  · calc
      l - a / t = (t * l - a) / t := by field_simp
      _ ≤ d / t := div_le_div_of_nonneg_right hl ht.le
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  · calc
      t⁻¹ * d = d / t := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (t * u + b) / t := div_le_div_of_nonneg_right hu ht.le
      _ = u + b / t := by field_simp

private theorem common_power_cone_limit {C : Set (Finset I → ℝ)} (hC : IsClosed C)
    (hscale : ∀ {x : Finset I → ℝ} {c : ℝ}, x ∈ C → 0 ≤ c → c • x ∈ C)
    (l u : NonemptySubset I → ℝ) (a b : ℝ)
    (hpow : ∀ n : ℕ, 0 < n → ∃ d ∈ C, d ∅ = 0 ∧ ∀ A : NonemptySubset I,
      (n : ℝ) * l A - a ≤ d A.1 ∧ d A.1 ≤ (n : ℝ) * u A + b) :
    ∃ d ∈ C, ∀ A : NonemptySubset I, l A ≤ d A.1 ∧ d A.1 ≤ u A := by
  have hnorm : ∀ n : ℕ, ∃ x ∈ C, ∀ A : Finset I,
      extendNonemptyCoordinates l A - extendNonemptyCoordinates (fun _ => a) A / ((n : ℝ) + 1) ≤ x A ∧
      x A ≤ extendNonemptyCoordinates u A + extendNonemptyCoordinates (fun _ => b) A / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨d, hd, hzero, hb⟩ := hpow (n + 1) (Nat.succ_pos n)
    have ht : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    refine ⟨((n + 1 : ℕ) : ℝ)⁻¹ • d, hscale hd (inv_nonneg.mpr ht.le), fun A => ?_⟩
    by_cases hA : A.Nonempty
    · simpa only [extendNonemptyCoordinates, dif_pos hA, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one] using
        normalize_interval ht (hb ⟨A, hA⟩).1 (hb ⟨A, hA⟩).2
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      simp [extendNonemptyCoordinates, hzero]
  obtain ⟨d, hd, hb⟩ := closedSet_box_limit hC
    (extendNonemptyCoordinates l) (extendNonemptyCoordinates u)
    (extendNonemptyCoordinates (fun _ => a)) (extendNonemptyCoordinates (fun _ => b)) hnorm
  refine ⟨d, hd, fun A => ?_⟩
  simpa only [extendNonemptyCoordinates, dif_pos A.2] using hb A.1
/-- Constants-free density/relative-entropy conclusion of `lem:common`.

The only external parameter is the paper's approved tight-part preservation
input, used solely for closedness of the explicitly defined cone `D`.
The law, the independent powers, and every conditioning bound are proved. -/
theorem common_relativeEntropyCone_bounds
    (hMC : TightPartPreservesAlmostEntropic I) {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (hrsum : ∀ i, ∑ y, r i y = 1)
    (hI : 0 < Fintype.card I) :
    ∃ d ∈ relativeEntropyCone (I := I), ∀ A : NonemptySubset I,
      marginalLogSecondMoment w X r A.1 - momentPenaltyU w (marginalObservationFactor w X r) ≤ d A.1 ∧
      d A.1 ≤ marginalLogSecondMoment w X r A.1 + momentPenaltyV w (marginalObservationFactor w X r) := by
  apply common_power_cone_limit (relativeEntropyCone_isClosed hMC)
    (fun hx hc => relativeEntropyCone_smul hx hc)
    (fun A => marginalLogSecondMoment w X r A.1 - momentPenaltyU w (marginalObservationFactor w X r))
    (fun A => marginalLogSecondMoment w X r A.1 + momentPenaltyV w (marginalObservationFactor w X r))
    (commonEntropyConstant (Fintype.card (NonemptySubset I))) (2 * Real.log 8)
  intro n _hn
  obtain ⟨E, hE, hb⟩ := common_conditioned_power_KL_bounds hw hwsum X r hr hI n
  have hsum (i : I) : ∑ y, powerReference r n i y = 1 := by
    change (∑ y, powerWeight (r i) n y) = 1
    rw [sum_powerWeight, hrsum i, one_pow]
  have hd := relativeEntropyVector_mem_of_pos
    (conditionedWeight_nonneg (powerWeight_nonneg hw n) hE) (conditionedWeight_sum hE)
    (coordinatePower X n) (powerReference r n) (powerReference_pos hr n) hsum
  exact ⟨_, hd, relativeEntropyCone_normalized hd, hb⟩

/-- Constants-free counting/Shannon conclusion of `lem:common`. Its cone
membership and limiting passage require no external mathematical input. -/
theorem common_almostEntropicCone_bounds {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (hI : 0 < Fintype.card I) :
    let r : ∀ i, α i → ℝ := fun _ _ => 1
    ∃ h ∈ almostEntropicCone I, ∀ A : NonemptySubset I,
      -marginalLogSecondMoment w X r A.1 - momentPenaltyV w (marginalObservationFactor w X r) ≤ h A.1 ∧
      h A.1 ≤ -marginalLogSecondMoment w X r A.1 + momentPenaltyU w (marginalObservationFactor w X r) := by
  let r : ∀ i, α i → ℝ := fun _ _ => 1
  apply common_power_cone_limit (almostEntropicCone_isClosed I)
    (fun hx hc => almostEntropicCone_smul hx hc)
    (fun A => -marginalLogSecondMoment w X r A.1 - momentPenaltyV w (marginalObservationFactor w X r))
    (fun A => -marginalLogSecondMoment w X r A.1 + momentPenaltyU w (marginalObservationFactor w X r))
    (2 * Real.log 8) (commonEntropyConstant (Fintype.card (NonemptySubset I)))
  intro n _hn
  obtain ⟨E, hE, hb⟩ := common_conditioned_power_entropy_bounds hw hwsum X hI n
  have hd := entropicVectors_subset_almostEntropicCone I
    (entropyVector_mem_entropic (conditionedWeight (powerWeight w n) E)
      (conditionedWeight_nonneg (powerWeight_nonneg hw n) hE) (conditionedWeight_sum hE)
      (coordinatePower X n))
  exact ⟨_, hd, almostEntropic_empty hd, hb⟩
#print axioms common_conditioned_power_KL_bounds
#print axioms common_conditioned_power_entropy_bounds
#print axioms common_relativeEntropyCone_bounds
#print axioms common_almostEntropicCone_bounds

end

end EntropyConesInGraphHomomorphismProfiles


