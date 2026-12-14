import Papers.EntropyConesInGraphHomomorphismProfiles.TypeClassTables
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Uniform type-class entropy estimates

The error bound is uniform in empirical frequencies, so zero frequencies
and a changing sequence of rational empirical laws are retained.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- The error after the two leading terms of logarithmic Stirling. -/
def factorialRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n + n

@[simp] theorem factorialRemainder_zero : factorialRemainder 0 = 0 := by
  simp [factorialRemainder]

theorem factorialRemainder_eq (n : ℕ) (hn : n ≠ 0) :
    factorialRemainder n = Real.log (Stirling.stirlingSeq n) +
      (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) := by
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div (by exact_mod_cast hn) (Real.exp_ne_zero 1), Real.log_exp] at h
  unfold factorialRemainder
  linarith

/-- A global remainder estimate sufficient for varying empirical types. -/
theorem factorialRemainder_bounds (n : ℕ) :
    0 ≤ factorialRemainder n ∧ factorialRemainder n ≤ 1 + Real.log ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hlo := Stirling.log_stirlingSeq_bounded_by_constant n
    have hlog2upper : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    have hlog2lower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlo' : 0 ≤ Real.log (Stirling.stirlingSeq (n + 1)) := by linarith
    have hhi := Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
    change Real.log (Stirling.stirlingSeq (n + 1)) ≤ Real.log (Stirling.stirlingSeq 1) at hhi
    rw [Stirling.stirlingSeq_one, Real.log_div (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt (by norm_num)] at hhi
    have hhi' : Real.log (Stirling.stirlingSeq (n + 1)) ≤ 1 := by linarith
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hln0 : 0 ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hln := Real.log_le_log (by positivity : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ))
      (show 2 * ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 by nlinarith)
    rw [Real.log_pow] at hln
    norm_num only [Nat.cast_ofNat] at hln
    rw [factorialRemainder_eq (n + 1) (Nat.succ_ne_zero n)]
    constructor <;> linarith

variable {J Ω Ξ : Type*} [Fintype J] [Fintype Ω]

theorem sum_wordCount (w : J → Ω) : ∑ a, wordCount w a = Fintype.card J := by
  simpa only [wordCount, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv w)

omit [Fintype Ω] in
theorem wordCount_le (w : J → Ω) (a : Ω) : wordCount w a ≤ Fintype.card J :=
  Fintype.card_subtype_le _

/-- The probability law given by the empirical frequencies of a word. -/
def empiricalWeight (w : J → Ω) (a : Ω) : ℝ := wordCount w a / (Fintype.card J : ℝ)

omit [Fintype Ω] in
theorem empiricalWeight_nonneg (w : J → Ω) (a : Ω) : 0 ≤ empiricalWeight w a := by
  unfold empiricalWeight
  positivity

@[simp] theorem sum_empiricalWeight [Nonempty J] (w : J → Ω) : ∑ a, empiricalWeight w a = 1 := by
  have hN : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [empiricalWeight, ← Finset.sum_div, ← Nat.cast_sum, sum_wordCount, div_self hN]

theorem empiricalWeight_entropy_formula [Nonempty J] (w : J → Ω) :
    (Fintype.card J : ℝ) * finiteEntropy (empiricalWeight w) =
      (Fintype.card J : ℝ) * Real.log (Fintype.card J) -
        ∑ a, (wordCount w a : ℝ) * Real.log (wordCount w a) := by
  have hN : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp (a : Ω) : (Fintype.card J : ℝ) * Real.negMulLog (empiricalWeight w a) =
      (wordCount w a : ℝ) * Real.log (Fintype.card J) -
        (wordCount w a : ℝ) * Real.log (wordCount w a) := by
    by_cases ha : wordCount w a = 0
    · simp [empiricalWeight, ha]
    have ha' : (wordCount w a : ℝ) ≠ 0 := by exact_mod_cast ha
    rw [empiricalWeight, Real.negMulLog, Real.log_div ha' hN]
    field_simp
    ring
  rw [finiteEntropy, Finset.mul_sum]
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, sum_wordCount]

theorem log_typeClass_card (w : J → Ω) :
    Real.log (Fintype.card (WordTypeClass w)) = Real.log ((Fintype.card J).factorial : ℝ) -
      ∑ a, Real.log ((wordCount w a).factorial : ℝ) := by
  have hc : (Fintype.card (WordTypeClass w) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : (Fintype.card (WordTypeClass w) : ℝ) *
      (∏ a, ((wordCount w a).factorial : ℝ)) = ((Fintype.card J).factorial : ℝ) := by
    exact_mod_cast typeClass_card_mul_factorials w
  have hlog := congrArg Real.log hcard
  rw [Real.log_mul hc (by positivity), Real.log_prod (fun _ _ => by positivity)] at hlog
  linarith

theorem log_typeClass_card_sub_entropy [Nonempty J] (w : J → Ω) :
    Real.log (Fintype.card (WordTypeClass w)) -
        (Fintype.card J : ℝ) * finiteEntropy (empiricalWeight w) =
      factorialRemainder (Fintype.card J) - ∑ a, factorialRemainder (wordCount w a) := by
  rw [log_typeClass_card, empiricalWeight_entropy_formula]
  simp only [factorialRemainder, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Nat.cast_sum, sum_wordCount]
  ring

theorem abs_log_typeClass_card_sub_entropy_le [Nonempty J] (w : J → Ω) :
    |Real.log (Fintype.card (WordTypeClass w)) -
        (Fintype.card J : ℝ) * finiteEntropy (empiricalWeight w)| ≤
      ((Fintype.card Ω : ℝ) + 1) * (1 + Real.log ((Fintype.card J : ℝ) + 1)) := by
  rw [log_typeClass_card_sub_entropy]
  have hN := factorialRemainder_bounds (Fintype.card J)
  have hs0 : 0 ≤ ∑ a, factorialRemainder (wordCount w a) :=
    Finset.sum_nonneg fun a _ => (factorialRemainder_bounds _).1
  have hs : (∑ a, factorialRemainder (wordCount w a)) ≤
      (Fintype.card Ω : ℝ) * (1 + Real.log ((Fintype.card J : ℝ) + 1)) := by
    calc
      _ ≤ ∑ _a : Ω, (1 + Real.log ((Fintype.card J : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro a _
        apply (factorialRemainder_bounds _).2.trans
        apply add_le_add le_rfl
        apply Real.log_le_log (by positivity)
        exact add_le_add (by exact_mod_cast wordCount_le w a) le_rfl
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have habs := abs_sub (factorialRemainder (Fintype.card J))
    (∑ a, factorialRemainder (wordCount w a))
  rw [abs_of_nonneg hN.1, abs_of_nonneg hs0] at habs
  nlinarith [hN.2]

theorem normalized_typeClass_entropy_error_le [Nonempty J] (w : J → Ω) :
    |Real.log (Fintype.card (WordTypeClass w)) / (Fintype.card J : ℝ) -
        finiteEntropy (empiricalWeight w)| ≤
      (((Fintype.card Ω : ℝ) + 1) * (1 + Real.log ((Fintype.card J : ℝ) + 1))) /
        (Fintype.card J : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have heq : Real.log (Fintype.card (WordTypeClass w)) / (Fintype.card J : ℝ) -
      finiteEntropy (empiricalWeight w) =
      (Real.log (Fintype.card (WordTypeClass w)) -
        (Fintype.card J : ℝ) * finiteEntropy (empiricalWeight w)) / (Fintype.card J : ℝ) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (abs_log_typeClass_card_sub_entropy_le w) hN.le

#print axioms factorialRemainder_bounds
#print axioms normalized_typeClass_entropy_error_le

omit [Fintype Ω] in
theorem finitePushforward_uniformWordWeight (w : J → Ω) :
    finitePushforward (fun _ : J => (Fintype.card J : ℝ)⁻¹) w = empiricalWeight w := by
  funext a
  simp only [finitePushforward, empiricalWeight, wordCount, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem empiricalWeight_pushforward [Fintype Ξ] (w : J → Ω) (f : Ω → Ξ) :
    finitePushforward (empiricalWeight w) f = empiricalWeight (f ∘ w) := by
  rw [← finitePushforward_uniformWordWeight w, finitePushforward_comp]
  exact finitePushforward_uniformWordWeight (f ∘ w)

/-- Uniform error control yields convergence even when the empirical law and
the finite word domain both vary. -/
theorem typeClass_entropy_error_tendsto {K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] (w : ∀ n, K n → Ω)
    (hsize : Tendsto (fun n => (Fintype.card (K n) : ℝ)) atTop atTop) :
    Tendsto (fun n => Real.log (Fintype.card (WordTypeClass (w n))) /
      (Fintype.card (K n) : ℝ) - finiteEntropy (empiricalWeight (w n))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log ((Fintype.card (K n) : ℝ) + 1) /
      (Fintype.card (K n) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 hsize)
  have hinv : Tendsto (fun n => (1 : ℝ) / (Fintype.card (K n) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsize
  have hB : Tendsto (fun n => (((Fintype.card Ω : ℝ) + 1) *
      (1 + Real.log ((Fintype.card (K n) : ℝ) + 1))) / (Fintype.card (K n) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, add_div, mul_zero, zero_add] using
      (hinv.add hlog).const_mul ((Fintype.card Ω : ℝ) + 1)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun n => normalized_typeClass_entropy_error_le (w n)) hB

theorem typeClass_log_card_tendsto_of_empirical {K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] (w : ∀ n, K n → Ω)
    (hsize : Tendsto (fun n => (Fintype.card (K n) : ℝ)) atTop atTop)
    {p : Ω → ℝ} (hp : Tendsto (fun n => empiricalWeight (w n)) atTop (𝓝 p)) :
    Tendsto (fun n => Real.log (Fintype.card (WordTypeClass (w n))) /
      (Fintype.card (K n) : ℝ)) atTop (𝓝 (finiteEntropy p)) := by
  have hH := continuous_finiteEntropy.continuousAt.tendsto.comp hp
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (typeClass_entropy_error_tendsto w hsize).add hH

#print axioms typeClass_log_card_tendsto_of_empirical

end

end EntropyConesInGraphHomomorphismProfiles



