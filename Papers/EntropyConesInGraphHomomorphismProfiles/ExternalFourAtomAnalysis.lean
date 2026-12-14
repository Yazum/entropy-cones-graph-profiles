import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyDefinitions
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The elementary analytic limit in the four-atom obstruction -/

open scoped Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom

noncomputable section

def signal (ε : ℝ) : ℝ :=
  Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)

def defect (ε : ℝ) : ℝ :=
  2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 - ε) -
    Real.negMulLog (1 / 2 + ε)

@[simp] theorem signal_zero : signal 0 = 0 := by simp [signal]
@[simp] theorem defect_zero : defect 0 = 0 := by simp [defect]; ring

theorem signal_derivative : HasDerivAt signal (Real.log 2) 0 := by
  have h₁ := (Real.hasDerivAt_negMulLog (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp 0
    ((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id 0))
  have h₂ := (Real.hasDerivAt_negMulLog (by norm_num : (1 / 2 + (0 : ℝ)) ≠ 0)).comp 0
    ((hasDerivAt_const (0 : ℝ) (1 / 2)).add (hasDerivAt_id 0))
  convert (h₁.add h₂).sub_const (Real.negMulLog (1 / 2)) using 1
  simp

theorem defect_derivative : HasDerivAt defect 0 0 := by
  have h₁ := (Real.hasDerivAt_negMulLog (by norm_num : (1 / 2 - (0 : ℝ)) ≠ 0)).comp 0
    ((hasDerivAt_const (0 : ℝ) (1 / 2)).sub (hasDerivAt_id 0))
  have h₂ := (Real.hasDerivAt_negMulLog (by norm_num : (1 / 2 + (0 : ℝ)) ≠ 0)).comp 0
    ((hasDerivAt_const (0 : ℝ) (1 / 2)).add (hasDerivAt_id 0))
  convert ((hasDerivAt_const (0 : ℝ) (2 * Real.negMulLog (1 / 2))).sub h₁).sub h₂
    using 1
  simp

theorem exists_negative_signal_penalty (L : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ -signal ε + L * defect ε < 0 := by
  have hd : HasDerivAt (fun ε => -signal ε + L * defect ε) (-Real.log 2) 0 := by
    convert signal_derivative.neg.add (defect_derivative.const_mul L) using 1
    ring
  have ht : Tendsto (fun ε => (-signal ε + L * defect ε) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log 2)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hn : -Real.log 2 < 0 := neg_neg_of_pos (Real.log_pos (by norm_num))
  have he := ht.eventually_lt_const hn
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε', hneg⟩ := (hp.and (hq.and he)).exists
  exact ⟨ε, hε, hε'.le, by simpa using (div_lt_iff₀ hε).mp hneg⟩

#print axioms exists_negative_signal_penalty

end
end EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom
