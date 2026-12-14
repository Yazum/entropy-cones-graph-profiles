import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalFourAtomAnalysis

/-! # A finite-law obstruction to every unconditional Ingleton penalty

This proves the four-atom calculation in Kaced--Romashchenko,
arXiv:1207.5742v4, Claim 5, with natural logarithms.
-/

open scoped Classical Topology
open Filter
open EntropyConesInGraphHomomorphismProfiles.ExternalNonpoly

namespace EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom

noncomputable section

theorem entropy_empty (ε : ℝ) : h ε ∅ = 0 :=
  entropyVector_empty (weight ε) (weight_sum ε) observation

theorem mi_AB (ε : ℝ) : mi (h ε) {0} {1} = 0 := by
  have hs := Real.negMulLog_mul (1 - 2 * ε) (1 / 2)
  have ht := Real.negMulLog_mul (2 * ε) (1 / 2)
  rw [show (1 - 2 * ε) * (1 / 2) = 1 / 2 - ε by ring] at hs
  rw [show (2 * ε) * (1 / 2) = ε by ring] at ht
  have he : mi (h ε) {0} {1} = h ε {0} + h ε {1} - h ε ∅ - h ε {0, 1} := by
    unfold mi cmi
    congr 2
  rw [he, entropy_A, entropy_B, entropy_AB, entropy_empty]
  linarith

theorem cmi_CD_A (ε : ℝ) : cmi (h ε) {2} {3} {0} = 0 := by
  have he : cmi (h ε) {2} {3} {0} =
      h ε {0, 2} + h ε {0, 3} - h ε {0} - h ε {0, 2, 3} := by
    unfold cmi
    congr 4 <;> decide
  rw [he, entropy_AC, entropy_AD, entropy_A, entropy_ACD]
  ring

theorem cmi_CD_B (ε : ℝ) : cmi (h ε) {2} {3} {1} = 0 := by
  have he : cmi (h ε) {2} {3} {1} =
      h ε {1, 2} + h ε {1, 3} - h ε {1} - h ε {1, 2, 3} := by
    unfold cmi
    congr 4 <;> decide
  rw [he, entropy_BC, entropy_BD, entropy_B, entropy_BCD]
  ring

theorem mi_CD (ε : ℝ) : mi (h ε) {2} {3} = signal ε := by
  have he : mi (h ε) {2} {3} = h ε {2} + h ε {3} - h ε ∅ - h ε {2, 3} := by
    unfold mi cmi
    congr 2
  rw [he, entropy_C, entropy_D, entropy_CD, entropy_empty]
  unfold signal
  ring

theorem cmi_BC_D (ε : ℝ) : cmi (h ε) {1} {2} {3} = defect ε := by
  have he : cmi (h ε) {1} {2} {3} =
      h ε {1, 3} + h ε {2, 3} - h ε {3} - h ε {1, 2, 3} := by
    unfold cmi
    congr 3
  rw [he, entropy_BD, entropy_CD, entropy_D, entropy_BCD]
  unfold defect
  ring

theorem ingleton_eq (ε : ℝ) : ingleton (h ε) {0} {1} {2} {3} = -signal ε := by
  simp [ingleton, cmi_CD_A, cmi_CD_B, mi_AB, mi_CD]

theorem exists_negative_penalty (L₁ L₂ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ingleton (h ε) {0} {1} {2} {3} + L₁ * cmi (h ε) {1} {2} {3} +
        L₂ * cmi (h ε) {2} {3} {1} < 0 := by
  obtain ⟨ε, hε, hε', hneg⟩ := exists_negative_signal_penalty L₁
  refine ⟨ε, hε, hε', ?_⟩
  simpa only [ingleton_eq, cmi_BC_D, cmi_CD_B, mul_zero, add_zero] using hneg

#print axioms exists_negative_penalty

end
end EntropyConesInGraphHomomorphismProfiles.ExternalFourAtom
