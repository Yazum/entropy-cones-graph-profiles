import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure

/-! # Nonnegative modular vectors belong to the almost-entropic cone

Each coordinate modular ray is realized by one uniform bit, and arbitrary
nonnegative coefficients follow from the definition as a closed conic hull.
No external entropy-cone theorem is used here.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

theorem finiteEntropy_pushforward_const {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (w : Ω → ℝ) (hwsum : ∑ x, w x = 1) (c : Ξ) :
    finiteEntropy (finitePushforward w (fun _ => c)) = 0 := by
  have hpush (y : Ξ) : finitePushforward w (fun _ => c) y = if c = y then 1 else 0 := by
    by_cases hy : c = y
    · simpa [finitePushforward, hy] using hwsum
    · simp [finitePushforward, hy]
  simp only [finiteEntropy, hpush]
  apply Finset.sum_eq_zero
  intro y _
  split_ifs <;> simp

variable {I : Type} [Fintype I]

def oneBitObservation (i : I) (b : Bool) (j : I) : Bool := if j = i then b else false

theorem uniformBit_entropy :
    finiteEntropy (fun _ : Bool => (1 / 2 : ℝ)) = Real.log 2 := by
  norm_num [finiteEntropy, Real.negMulLog, Real.log_div]
  ring

omit [Fintype I] in
theorem oneBit_entropyVector (i : I) (A : Finset I) :
    entropyVector (fun _ : Bool => (1 / 2 : ℝ)) (oneBitObservation i) A =
      if i ∈ A then Real.log 2 else 0 := by
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    unfold entropyVector marginalWeight
    rw [finiteEntropy_pushforward_injective (by intro x; norm_num)]
    · exact uniformBit_entropy
    · intro b c hbc
      have h := congrFun hbc ⟨i, hi⟩
      simpa [restrictObservation, oneBitObservation] using h
  · rw [if_neg hi]
    have hc : restrictObservation (oneBitObservation i) A =
        fun _ : Bool => fun _ : A => false := by
      funext b j
      have hj : j.1 ≠ i := fun h => hi (h ▸ j.2)
      simp [restrictObservation, oneBitObservation, hj]
    unfold entropyVector marginalWeight
    rw [hc]
    exact finiteEntropy_pushforward_const _ (by norm_num) _

omit [Fintype I] in
theorem oneBit_modular_entropyVector (i : I) :
    entropyVector (fun _ : Bool => (1 / 2 : ℝ)) (oneBitObservation i) =
      (Real.log 2) • modularMap (fun j => if j = i then (1 : ℝ) else 0) := by
  funext A
  rw [oneBit_entropyVector]
  simp [modularMap_apply, Finset.sum_ite_eq', Pi.smul_apply]

omit [Fintype I] in
theorem modular_coordinate_mem_almostEntropicCone (i : I) :
    modularMap (fun j => if j = i then (1 : ℝ) else 0) ∈ almostEntropicCone I := by
  have hb : entropyVector (fun _ : Bool => (1 / 2 : ℝ)) (oneBitObservation i) ∈
      almostEntropicCone I :=
    entropicVectors_subset_almostEntropicCone I
      (entropyVector_mem_entropic _ (by intro x; norm_num) (by norm_num) _)
  rw [oneBit_modular_entropyVector] at hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := almostEntropicCone_smul hb (inv_nonneg.mpr hlog.le)
  simpa only [smul_smul, inv_mul_cancel₀ hlog.ne', one_smul] using hs

theorem modular_mem_almostEntropicCone (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    modularMap b ∈ almostEntropicCone I := by
  have heq : modularMap b =
      ∑ i : I, b i • modularMap (fun j => if j = i then (1 : ℝ) else 0) := by
    funext A
    simp [modularMap_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_ite_eq', mul_ite]
  rw [heq]
  exact (almostEntropicCone I).sum_mem fun i _ =>
    almostEntropicCone_smul (modular_coordinate_mem_almostEntropicCone i) (hb i)

theorem almostEntropic_lastIncrement_nonneg {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (i : I) : 0 ≤ lastIncrementMap h i :=
  sub_nonneg.mpr (almostEntropic_mono hh (Finset.erase_subset i Finset.univ))

end

#print axioms modular_mem_almostEntropicCone
#print axioms almostEntropic_lastIncrement_nonneg

end EntropyConesInGraphHomomorphismProfiles
