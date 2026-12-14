import Papers.EntropyConesInGraphHomomorphismProfiles.TypeClassAsymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Explicit rational empirical approximation of a finite real probability law

Rounding each (n+1)p(a) down and adding one gives an actual finite word.
Every type-class marginal has normalized logarithmic cardinality converging
to its original Shannon entropy. Zero original atoms are allowed.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ : Type*} [Fintype Ω]

theorem continuous_finitePushforward_weights (f : Ω → Ξ) :
    Continuous (fun p : Ω → ℝ => finitePushforward p f) := by
  apply continuous_pi
  intro y
  unfold finitePushforward
  apply continuous_finsetSum
  intro x _
  split_ifs <;> fun_prop

/-- Positive integer counts approximating arbitrary nonnegative real weights. -/
def approximationCount (p : Ω → ℝ) (n : ℕ) (a : Ω) : ℕ :=
  ⌊((n : ℝ) + 1) * p a⌋₊ + 1

/-- A literal finite set of word positions, one block for each letter. -/
abbrev ApproximationPositions (p : Ω → ℝ) (n : ℕ) :=
  Σ a : Ω, Fin (approximationCount p n a)

instance approximationPositionsNonempty [Nonempty Ω] (p : Ω → ℝ) (n : ℕ) :
    Nonempty (ApproximationPositions p n) :=
  ⟨⟨Classical.arbitrary Ω, ⟨0, Nat.succ_pos _⟩⟩⟩

/-- The word records its block label. -/
def approximationWord (p : Ω → ℝ) (n : ℕ) : ApproximationPositions p n → Ω := Sigma.fst

private def sigmaFstFiberEquiv {β : Ω → Type*} (a : Ω) :
    {z : Sigma β // z.1 = a} ≃ β a where
  toFun z := z.2 ▸ z.1.2
  invFun x := ⟨⟨a, x⟩, rfl⟩
  left_inv := by rintro ⟨⟨b, x⟩, hb⟩; cases hb; rfl
  right_inv _ := rfl

@[simp] theorem wordCount_approximationWord (p : Ω → ℝ) (n : ℕ) (a : Ω) :
    wordCount (approximationWord p n) a = approximationCount p n a := by
  change Fintype.card {z : ApproximationPositions p n // z.1 = a} = _
  rw [Fintype.card_congr (sigmaFstFiberEquiv a), Fintype.card_fin]

@[simp] theorem card_approximationPositions (p : Ω → ℝ) (n : ℕ) :
    Fintype.card (ApproximationPositions p n) = ∑ a, approximationCount p n a := by
  simp only [ApproximationPositions, Fintype.card_sigma, Fintype.card_fin]

omit [Fintype Ω] in
theorem approximationCount_ratio_bounds {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n : ℕ) (a : Ω) :
    p a ≤ (approximationCount p n a : ℝ) / ((n : ℝ) + 1) ∧
      (approximationCount p n a : ℝ) / ((n : ℝ) + 1) ≤ p a + 1 / ((n : ℝ) + 1) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl := Nat.floor_le (mul_nonneg hd.le (hp a))
  have hfr := Nat.lt_floor_add_one (((n : ℝ) + 1) * p a)
  simp only [approximationCount, Nat.cast_add, Nat.cast_one]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    have hc : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := div_mul_cancel₀ _ hd.ne'
    nlinarith

omit [Fintype Ω] in
theorem approximationCount_ratio_tendsto {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a) (a : Ω) :
    Tendsto (fun n : ℕ => (approximationCount p n a : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 (p a)) := by
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hi.const_add (p a))
  · exact fun n => (approximationCount_ratio_bounds hp n a).1
  · intro n
    simpa only [one_div] using (approximationCount_ratio_bounds hp n a).2

theorem approximationSize_ratio_tendsto {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hpsum : ∑ a, p a = 1) :
    Tendsto (fun n : ℕ => (Fintype.card (ApproximationPositions p n) : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 1) := by
  have hh := tendsto_finsetSum Finset.univ (fun a _ => approximationCount_ratio_tendsto hp a)
  simpa only [← Finset.sum_div, ← Nat.cast_sum, ← card_approximationPositions, hpsum] using hh

theorem approximationSize_ge {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hpsum : ∑ a, p a = 1) (n : ℕ) :
    (n : ℝ) + 1 ≤ (Fintype.card (ApproximationPositions p n) : ℝ) := by
  have hh := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    (approximationCount_ratio_bounds hp n a).1)
  simp only [hpsum, ← Finset.sum_div, ← Nat.cast_sum, ← card_approximationPositions] at hh
  simpa only [one_mul] using (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hh

theorem approximationSize_tendsto {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hpsum : ∑ a, p a = 1) :
    Tendsto (fun n : ℕ => (Fintype.card (ApproximationPositions p n) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (approximationSize_ge hp hpsum)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem empirical_approximation_tendsto [Nonempty Ω] {p : Ω → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1) :
    Tendsto (fun n => empiricalWeight (approximationWord p n)) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro a
  have hq := (approximationCount_ratio_tendsto hp a).div
    (approximationSize_ratio_tendsto hp hpsum) one_ne_zero
  have hq' : Tendsto (fun n : ℕ => ((approximationCount p n a : ℝ) / ((n : ℝ) + 1)) /
      ((Fintype.card (ApproximationPositions p n) : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (p a)) := by simpa using hq
  apply hq'.congr'
  exact Eventually.of_forall fun n => by
    simp only [empiricalWeight, wordCount_approximationWord]
    have hd : (n : ℝ) + 1 ≠ 0 := by positivity
    have hN : (Fintype.card (ApproximationPositions p n) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- Each real finite law is realized by a sequence of actual type classes,
with all observation entropies approached at one common diverging scale. -/
theorem approximationWord_log_typeClass_tendsto [Nonempty Ω] [Fintype Ξ]
    {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1) (f : Ω → Ξ) :
    Tendsto (fun n => Real.log (Fintype.card (WordTypeClass (f ∘ approximationWord p n))) /
      (Fintype.card (ApproximationPositions p n) : ℝ))
      atTop (𝓝 (finiteEntropy (finitePushforward p f))) := by
  apply typeClass_log_card_tendsto_of_empirical _ (approximationSize_tendsto hp hpsum)
  have hh := (continuous_finitePushforward_weights f).continuousAt.tendsto.comp
    (empirical_approximation_tendsto hp hpsum)
  simpa only [Function.comp_def, empiricalWeight_pushforward] using hh

#print axioms empirical_approximation_tendsto
#print axioms approximationWord_log_typeClass_tendsto

end

end EntropyConesInGraphHomomorphismProfiles

