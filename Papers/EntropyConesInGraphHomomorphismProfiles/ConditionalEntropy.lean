import Papers.EntropyConesInGraphHomomorphismProfiles.MarginalRelativeEntropy

/-!
# Conditional finite laws, entropy, and KL

Conditioning on a zero-mass fiber produces zero weights. Probability and
support hypotheses are stated at the points where a nonnull fiber is used.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ Z : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z]

/-- The actual normalized law on a fiber, zero on a null fiber. -/
def conditionalWeight (w : Ω → ℝ) (Y : Ω → Ξ) (y : Ξ) (x : Ω) : ℝ :=
  (if Y x = y then w x else 0) / finitePushforward w Y y

omit [Fintype Ξ] in
theorem conditionalWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (y : Ξ) (x : Ω) : 0 ≤ conditionalWeight w Y y x := by
  apply div_nonneg _ (finitePushforward_nonneg hw Y y)
  split_ifs <;> simp_all

omit [Fintype Ξ] in
theorem conditionalWeight_eq_zero_of_null {w : Ω → ℝ} (Y : Ω → Ξ) (y : Ξ)
    (hy : finitePushforward w Y y = 0) : conditionalWeight w Y y = 0 := by
  funext x
  simp [conditionalWeight, hy]

omit [Fintype Ξ] in
theorem conditionalWeight_sum {w : Ω → ℝ} (Y : Ω → Ξ) (y : Ξ)
    (hy : finitePushforward w Y y ≠ 0) : ∑ x, conditionalWeight w Y y x = 1 := by
  simp only [conditionalWeight, ← Finset.sum_div]
  exact div_self hy

omit [Fintype Ξ] in
theorem weighted_conditionalWeight {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (y : Ξ) (x : Ω) :
    finitePushforward w Y y * conditionalWeight w Y y x = if Y x = y then w x else 0 := by
  by_cases hy : finitePushforward w Y y = 0
  · have hh : (if Y x = y then w x else 0) = 0 := by
      split_ifs with hxy
      · have hx := le_finitePushforward hw Y x
        rw [hxy, hy] at hx
        exact le_antisymm hx (hw x)
      · rfl
    simp [hy, hh]
  · unfold conditionalWeight
    field_simp

/-- The law of total expectation in finite-sum form. -/
theorem conditionalExpectation_total {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (f : Ξ → Ω → ℝ) :
    ∑ y, finitePushforward w Y y * finiteExpectation (conditionalWeight w Y y) (f y) =
      finiteExpectation w (fun x => f (Y x) x) := by
  simp only [finiteExpectation, Finset.mul_sum, ← mul_assoc, weighted_conditionalWeight hw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

omit [Fintype Ξ] [Fintype Z] in
/-- The conditional marginal is the joint marginal divided by the fiber mass. -/
theorem finitePushforward_conditionalWeight (w : Ω → ℝ) (X : Ω → Z)
    (Y : Ω → Ξ) (y : Ξ) (z : Z) :
    finitePushforward (conditionalWeight w Y y) X z =
      finitePushforward w (fun x => (X x, Y x)) (z, y) / finitePushforward w Y y := by
  simp only [finitePushforward, conditionalWeight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hX : X x = z <;> by_cases hY : Y x = y <;>
    simp [hX, hY, Prod.mk.injEq]

omit [Fintype Ξ] [Fintype Z] in
/-- Joint marginal mass equals the conditioning mass times the conditional
marginal, also on null fibers. -/
theorem finitePushforward_joint_eq {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) (y : Ξ) (z : Z) :
    finitePushforward w (fun x => (X x, Y x)) (z, y) =
      finitePushforward w Y y * finitePushforward (conditionalWeight w Y y) X z := by
  simp only [finitePushforward, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hX : X x = z
  · simp only [hX, if_true]
    simpa only [finitePushforward, Prod.mk.injEq, true_and] using
      (weighted_conditionalWeight hw Y y x).symm
  · simp [hX, Prod.mk.injEq]

omit [Fintype Ξ] in
theorem finitePushforward_injective_apply (w : Ω → ℝ) (X : Ω → Ξ)
    (hX : Function.Injective X) (x : Ω) : finitePushforward w X (X x) = w x := by
  simp [finitePushforward, hX.eq_iff]

/-- Injective observation preserves entropy; its unused output letters have
zero weight and need not be removed. -/
theorem finiteEntropy_pushforward_inj (w : Ω → ℝ) (X : Ω → Ξ)
    (hX : Function.Injective X) : finiteEntropy (finitePushforward w X) = finiteEntropy w := by
  rw [finiteEntropy_pushforward_eq]
  simp only [finitePushforward_injective_apply w X hX, finiteExpectation, finiteEntropy,
    Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- Conditional Shannon entropy of actual finite observations. -/
def conditionalEntropy (w : Ω → ℝ) (X : Ω → Z) (Y : Ω → Ξ) : ℝ :=
  ∑ y, finitePushforward w Y y * finiteEntropy (finitePushforward (conditionalWeight w Y y) X)

theorem finiteEntropy_pair_chain {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) :
    finiteEntropy (finitePushforward w (fun x => (X x, Y x))) =
      finiteEntropy (finitePushforward w Y) + conditionalEntropy w X Y := by
  unfold finiteEntropy conditionalEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [finitePushforward_joint_eq hw X Y, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hnorm (y : Ξ) :
      (∑ z, finitePushforward (conditionalWeight w Y y) X z) *
        Real.negMulLog (finitePushforward w Y y) = Real.negMulLog (finitePushforward w Y y) := by
    rw [sum_finitePushforward]
    by_cases hy : finitePushforward w Y y = 0
    · simp [hy]
    · rw [conditionalWeight_sum Y y hy, one_mul]
  simp only [hnorm]
  rfl

theorem conditionalEntropy_eq_sub {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) :
    conditionalEntropy w X Y = finiteEntropy (finitePushforward w (fun x => (X x, Y x))) -
      finiteEntropy (finitePushforward w Y) := by rw [finiteEntropy_pair_chain hw X Y]; ring

/-- Exact KL chain rule for a finite observation. Support conditions are
explicit; neither the original law nor the reference must have full support. -/
theorem finiteKL_chain {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hsupport : ∀ x, r x = 0 → p x = 0) (Y : Ω → Ξ) :
    finiteKL p r = finiteKL (finitePushforward p Y) (finitePushforward r Y) +
      ∑ y, finitePushforward p Y y * finiteKL (conditionalWeight p Y y) (conditionalWeight r Y y) := by
  have hsecond := conditionalExpectation_total hp Y
    (fun y x => Real.log (conditionalWeight p Y y x / conditionalWeight r Y y x))
  change (∑ y, finitePushforward p Y y * finiteKL (conditionalWeight p Y y) (conditionalWeight r Y y)) = _ at hsecond
  rw [hsecond]
  unfold finiteKL
  rw [finitePushforward_expectation]
  simp only [finiteExpectation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hpx : p x = 0
  · simp [hpx]
  have hpY : 0 < finitePushforward p Y (Y x) :=
    lt_of_lt_of_le (lt_of_le_of_ne (hp x) (Ne.symm hpx)) (le_finitePushforward hp Y x)
  have hrx : r x ≠ 0 := fun h => hpx (hsupport x h)
  have hrY : 0 < finitePushforward r Y (Y x) :=
    lt_of_lt_of_le (lt_of_le_of_ne (hr x) (Ne.symm hrx)) (le_finitePushforward hr Y x)
  simp only [conditionalWeight, if_true]
  rw [Real.log_div hpx hrx, Real.log_div hpY.ne' hrY.ne',
    Real.log_div (div_ne_zero hpx hpY.ne') (div_ne_zero hrx hrY.ne'),
    Real.log_div hpx hpY.ne', Real.log_div hrx hrY.ne']
  ring

/-- Relative entropy cannot increase under a finite observation. -/
theorem finiteKL_pushforward_le {p r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hsupport : ∀ x, r x = 0 → p x = 0) (Y : Ω → Ξ) :
    finiteKL (finitePushforward p Y) (finitePushforward r Y) ≤ finiteKL p r := by
  rw [finiteKL_chain hp hr hsupport Y]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro y _
  by_cases hy : finitePushforward p Y y = 0
  · simp [hy]
  have hrY : finitePushforward r Y y ≠ 0 := by
    intro hrY
    have hpY : 0 < finitePushforward p Y y :=
      lt_of_le_of_ne (finitePushforward_nonneg hp Y y) (Ne.symm hy)
    obtain ⟨x, hxy, hx⟩ := (finitePushforward_pos_iff hp Y y).mp hpY
    have hrx : r x ≠ 0 := fun h => hx.ne' (hsupport x h)
    have hh := le_finitePushforward hr Y x
    rw [hxy, hrY] at hh
    exact hrx (le_antisymm hh (hr x))
  apply mul_nonneg (finitePushforward_nonneg hp Y y)
  apply finiteKL_nonneg (conditionalWeight_nonneg hp Y y) (conditionalWeight_nonneg hr Y y)
    (conditionalWeight_sum Y y hy) (conditionalWeight_sum Y y hrY)
  intro x hx
  unfold conditionalWeight at hx ⊢
  by_cases hxy : Y x = y
  · simp only [hxy, if_true] at hx ⊢
    have hrx : r x = 0 := (div_eq_zero_iff.mp hx).resolve_right hrY
    rw [hsupport x hrx, zero_div]
  · simp [hxy]

/-- The divergence cost of conditioning on one event is exactly its negative
log probability, even when the original law has zero atom weights. -/
theorem finiteKL_conditionedWeight {w : Ω → ℝ} {E : Finset Ω}
    (hE : 0 < finiteMass w E) :
    finiteKL (conditionedWeight w E) w = -Real.log (finiteMass w E) := by
  have heq : finiteKL (conditionedWeight w E) w =
      ∑ x, conditionedWeight w E x * (-Real.log (finiteMass w E)) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : conditionedWeight w E x = 0
    · simp [hx]
    obtain ⟨hxE, hwx⟩ := (conditionedWeight_support hE x).mp hx
    have hratio : conditionedWeight w E x / w x = (finiteMass w E)⁻¹ := by
      simp only [conditionedWeight, if_pos hxE]
      field_simp
    rw [hratio, Real.log_inv]
  rw [heq, ← Finset.sum_mul, conditionedWeight_sum hE, one_mul]

#print axioms finiteEntropy_pair_chain
#print axioms finiteKL_chain
#print axioms finiteKL_pushforward_le
#print axioms finiteKL_conditionedWeight

end

end EntropyConesInGraphHomomorphismProfiles


