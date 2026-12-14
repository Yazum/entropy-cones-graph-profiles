import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyIdentities

/-! # The four-atom family used for entropy nonpolyhedrality

Kaced--Romashchenko, arXiv:1207.5742v4, Claim 5. This file constructs the
actual finite probability law and computes the needed marginal entropies.
The logarithms are natural logarithms, as throughout this formalization.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom

noncomputable section

def weight (ε : ℝ) : Fin 4 → ℝ := ![1 / 2 - ε, 1 / 2 - ε, ε, ε]

def observation : Fin 4 → Fin 4 → Fin 2 :=
  ![![0, 0, 0, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]]

def h (ε : ℝ) : Finset (Fin 4) → ℝ := entropyVector (weight ε) observation

theorem weight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    ∀ i, 0 ≤ weight ε i := by
  intro i
  fin_cases i <;> simp [weight] <;> linarith

theorem weight_sum (ε : ℝ) : ∑ i, weight ε i = 1 := by
  simp [weight, Fin.sum_univ_succ]
  ring

theorem h_entropic {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    h ε ∈ EntropicVectors (Fin 4) :=
  entropyVector_mem_entropic (weight ε) (weight_nonneg hε hε')
    (weight_sum ε) observation

theorem h_almostEntropic {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    h ε ∈ almostEntropicCone (Fin 4) :=
  entropicVectors_subset_almostEntropicCone _ (h_entropic hε hε')

private theorem restrict_eq_iff (A : Finset (Fin 4)) (x y : Fin 4) :
    restrictObservation observation A x = restrictObservation observation A y ↔
      ∀ i ∈ A, observation x i = observation y i := by
  constructor
  · intro he i hi
    exact congrFun he ⟨i, hi⟩
  · intro he
    funext i
    exact he i i.property

private theorem h_eq_code (ε : ℝ) (A : Finset (Fin 4)) (code : Fin 4 → Fin 4)
    (hc : ∀ x y, (∀ i ∈ A, observation x i = observation y i) ↔ code x = code y) :
    h ε A = finiteEntropy (finitePushforward (weight ε) code) := by
  classical
  unfold h entropyVector marginalWeight
  have he := finiteEntropy_pushforward_eq_of_same_fibers (weight ε)
    (restrictObservation observation A) code
    (fun x y => (restrict_eq_iff A x y).trans (hc x y))
  exact (congrArg (fun t : Fintype (A → Fin 2) =>
    @finiteEntropy (A → Fin 2) t
      (finitePushforward (weight ε) (restrictObservation observation A)))
    (Subsingleton.elim _ _)).trans he

theorem entropy_A (ε : ℝ) : h ε {0} =
    Real.negMulLog (1 - 2 * ε) + Real.negMulLog (2 * ε) := by
  rw [h_eq_code ε {0} (![0, 0, 1, 1]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 0, 1, 1] : Fin 4 → Fin 4) = ![1 - 2 * ε, 2 * ε, 0, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals ring
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_B (ε : ℝ) : h ε {1} =
    2 * Real.negMulLog (1 / 2) := by
  rw [h_eq_code ε {1} (![0, 1, 0, 1]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 0, 1] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ), 1 / 2, 0, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_C (ε : ℝ) : h ε {2} =
    Real.negMulLog (1 - ε) + Real.negMulLog ε := by
  rw [h_eq_code ε {2} (![0, 0, 1, 0]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 0, 1, 0] : Fin 4 → Fin 4) = ![1 - ε, ε, 0, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals ring
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_D (ε : ℝ) : h ε {3} =
    Real.negMulLog (1 / 2 + ε) + Real.negMulLog (1 / 2 - ε) := by
  rw [h_eq_code ε {3} (![0, 1, 0, 0]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 0, 0] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) + ε, 1 / 2 - ε, 0, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_AB (ε : ℝ) : h ε {0, 1} =
    2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε := by
  rw [h_eq_code ε {0, 1} (![0, 1, 2, 3]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 3] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) - ε, 1 / 2 - ε, ε, ε] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue]
  ring

theorem entropy_AC (ε : ℝ) : h ε {0, 2} =
    Real.negMulLog (1 - 2 * ε) + 2 * Real.negMulLog ε := by
  rw [h_eq_code ε {0, 2} (![0, 0, 1, 2]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 0, 1, 2] : Fin 4 → Fin 4) = ![1 - 2 * ε, ε, ε, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
    all_goals ring
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_AD (ε : ℝ) : h ε {0, 3} =
    2 * Real.negMulLog (1 / 2 - ε) + Real.negMulLog (2 * ε) := by
  rw [h_eq_code ε {0, 3} (![0, 1, 2, 2]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 2] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) - ε, 1 / 2 - ε, 2 * ε, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
    all_goals ring
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_BC (ε : ℝ) : h ε {1, 2} =
    Real.negMulLog (1 / 2 - ε) + Real.negMulLog (1 / 2) + Real.negMulLog ε := by
  rw [h_eq_code ε {1, 2} (![0, 1, 2, 1]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 1] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) - ε, 1 / 2, ε, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_BD (ε : ℝ) : h ε {1, 3} =
    Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2 - ε) + Real.negMulLog ε := by
  rw [h_eq_code ε {1, 3} (![0, 1, 0, 2]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 0, 2] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ), 1 / 2 - ε, ε, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_CD (ε : ℝ) : h ε {2, 3} =
    Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2 - ε) + Real.negMulLog ε := by
  rw [h_eq_code ε {2, 3} (![0, 1, 2, 0]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 0] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ), 1 / 2 - ε, ε, 0] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.negMulLog_zero, Fin.isValue]
  ring

theorem entropy_ACD (ε : ℝ) : h ε {0, 2, 3} =
    2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε := by
  rw [h_eq_code ε {0, 2, 3} (![0, 1, 2, 3]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 3] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) - ε, 1 / 2 - ε, ε, ε] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue]
  ring

theorem entropy_BCD (ε : ℝ) : h ε {1, 2, 3} =
    2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε := by
  rw [h_eq_code ε {1, 2, 3} (![0, 1, 2, 3]) (by
    decide)]
  have hm : finitePushforward (weight ε) (![0, 1, 2, 3] : Fin 4 → Fin 4) = ![(1 / 2 : ℝ) - ε, 1 / 2 - ε, ε, ε] := by
    funext j
    fin_cases j <;> norm_num [finitePushforward, weight, Fin.sum_univ_succ]
    all_goals simp only [Fin.ext_iff]
    all_goals norm_num
  rw [hm]
  simp only [finiteEntropy, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue]
  ring

#print axioms h_entropic
#print axioms entropy_BCD

end
end EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom
