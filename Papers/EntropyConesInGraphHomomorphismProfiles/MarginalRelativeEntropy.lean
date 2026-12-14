import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventEntropy

/-!
# Finite marginal relative entropy and total correlation

The reference product may have zero weights when the actual law is supported
on it. Full support is only needed by the common-event moment construction.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

/-- Product reference weights on a coordinate set, including the empty set. -/
def productReference {α : I → Type*} (r : ∀ i, α i → ℝ) (A : Finset I)
    (y : ∀ i : A, α i.1) : ℝ := ∏ i, r i.1 (y i)

theorem productReference_nonneg {α : I → Type*} {r : ∀ i, α i → ℝ}
    (hr : ∀ i y, 0 ≤ r i y) (A : Finset I) (y : ∀ i : A, α i.1) :
    0 ≤ productReference r A y := Finset.prod_nonneg fun i _ => hr i.1 (y i)

theorem productReference_pos {α : I → Type*} {r : ∀ i, α i → ℝ}
    (hr : ∀ i y, 0 < r i y) (A : Finset I) (y : ∀ i : A, α i.1) :
    0 < productReference r A y := Finset.prod_pos fun i _ => hr i.1 (y i)

@[simp] theorem sum_productReference {α : I → Type*} [∀ i, Fintype (α i)]
    (r : ∀ i, α i → ℝ) (hrsum : ∀ i, ∑ y, r i y = 1) (A : Finset I) :
    ∑ y, productReference r A y = 1 := by
  change (∑ y : ∀ i : A, α i.1, ∏ i, r i.1 (y i)) = 1
  rw [← Fintype.prod_sum]
  simp [hrsum]

/-- KL as entropy minus a reference log expectation. The support implication
is essential because a zero reference weight is allowed. -/
theorem finiteKL_eq_neg_entropy_sub {p r : Ω → ℝ}
    (hsupport : ∀ x, r x = 0 → p x = 0) :
    finiteKL p r = -finiteEntropy p - finiteExpectation p (fun x => Real.log (r x)) := by
  simp only [finiteKL, finiteEntropy, finiteExpectation, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, Real.negMulLog, neg_mul, neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x = 0
  · simp [hp]
  · rw [Real.log_div hp (fun hr => hp (hsupport x hr)), mul_sub]

theorem finiteEntropy_pushforward_eq (w : Ω → ℝ) (X : Ω → Ξ) :
    finiteEntropy (finitePushforward w X) =
      -finiteExpectation w (fun x => Real.log (finitePushforward w X (X x))) := by
  unfold finiteEntropy
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [finitePushforward_expectation]
  rfl

variable {α : I → Type*} [∀ i, Fintype (α i)]

theorem marginalWeight_at_singleton (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (i : I) (x : Ω) :
    marginalWeight w X {i} (restrictObservation X {i} x) =
      finitePushforward w (fun y => X y i) (X x i) := by
  unfold marginalWeight finitePushforward
  apply Finset.sum_congr rfl
  intro y _
  have heq : restrictObservation X {i} y = restrictObservation X {i} x ↔ X y i = X x i := by
    simp [restrictObservation, funext_iff]
  simp only [heq]

/-- The singleton entropy uses the ordinary one-coordinate marginal. -/
theorem entropyVector_singleton (w : Ω → ℝ) (X : Ω → ∀ i, α i) (i : I) :
    entropyVector w X {i} = finiteEntropy (finitePushforward w (fun x => X x i)) := by
  unfold entropyVector marginalWeight
  rw [finiteEntropy_pushforward_eq, finiteEntropy_pushforward_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun z => w x * Real.log z) (marginalWeight_at_singleton w X i x)

/-- A marginal atom is dominated by each of its one-coordinate projections. -/
theorem marginalWeight_le_single {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (A : Finset I) (y : ∀ i : A, α i.1) (i : A) :
    marginalWeight w X A y ≤ finitePushforward w (fun x => X x i.1) (y i) := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : restrictObservation X A x = y
  · have hi : X x i.1 = y i := congrFun hx i
    simp only [hx, hi, if_true, le_refl]
  · simp only [hx, if_false]
    split_ifs <;> simp_all

/-- Product support follows from coordinate support; no strict positivity of
the actual law or of the reference law is imposed. -/
theorem marginalWeight_productReference_support {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hsupport : ∀ i y, r i y = 0 → finitePushforward w (fun x => X x i) y = 0)
    (A : Finset I) (y : ∀ i : A, α i.1) :
    productReference r A y = 0 → marginalWeight w X A y = 0 := by
  intro hr
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
  exact le_antisymm ((marginalWeight_le_single hw X A y i).trans_eq
    (hsupport i.1 (y i) hi)) (marginalWeight_nonneg hw X A y)

/-- The product-reference KL formula, expressed using the actual joint law. -/
theorem finiteKL_marginal_productReference {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hsupport : ∀ i y, r i y = 0 → finitePushforward w (fun x => X x i) y = 0)
    (A : Finset I) :
    finiteKL (marginalWeight w X A) (productReference r A) =
      -entropyVector w X A - ∑ i ∈ A, finiteExpectation w (fun x => Real.log (r i (X x i))) := by
  rw [finiteKL_eq_neg_entropy_sub (marginalWeight_productReference_support hw X r hsupport A)]
  congr 1
  change (∑ y, finitePushforward w (restrictObservation X A) y *
    Real.log (productReference r A y)) = _
  rw [finitePushforward_expectation]
  calc
    _ = ∑ x, w x * (∑ i : A, Real.log (r i.1 (X x i.1))) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : w x = 0
      · simp [hx]
      have hr (i : A) : r i.1 (X x i.1) ≠ 0 := by
        intro hi
        have hp := hsupport i.1 (X x i.1) hi
        have hh := le_finitePushforward hw (fun y => X y i.1) x
        rw [hp] at hh
        exact hx (le_antisymm hh (hw x))
      dsimp only [productReference, restrictObservation]
      rw [Real.log_prod (fun i _ => hr i)]
    _ = ∑ i : A, finiteExpectation w (fun x => Real.log (r i.1 (X x i.1))) := by
      simp only [Finset.mul_sum, finiteExpectation]
      exact Finset.sum_comm
    _ = _ := Finset.sum_coe_sort A (fun i => finiteExpectation w (fun x => Real.log (r i (X x i))))

/-- The relative-entropy vector of a law against a product reference. -/
def relativeEntropyVector (w : Ω → ℝ) (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (A : Finset I) : ℝ := finiteKL (marginalWeight w X A) (productReference r A)

/-- Singleton divergences plus total correlation give every product-reference
marginal divergence exactly. -/
theorem relativeEntropyVector_decomposition {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hsupport : ∀ i y, r i y = 0 → finitePushforward w (fun x => X x i) y = 0) :
    relativeEntropyVector w X r =
      modularMap (fun i => finiteKL (finitePushforward w (fun x => X x i)) (r i)) +
        totalCorrelationMap (entropyVector w X) := by
  funext A
  rw [relativeEntropyVector, finiteKL_marginal_productReference hw X r hsupport A]
  change _ = (∑ i ∈ A, finiteKL (finitePushforward w (fun x => X x i)) (r i)) +
    ((∑ i ∈ A, entropyVector w X {i}) - entropyVector w X A)
  have heq (i : I) : finiteKL (finitePushforward w (fun x => X x i)) (r i) =
      -entropyVector w X {i} - finiteExpectation w (fun x => Real.log (r i (X x i))) := by
    rw [finiteKL_eq_neg_entropy_sub (hsupport i), entropyVector_singleton,
      finiteExpectation, finitePushforward_expectation]
    rfl
  simp only [heq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Finite entropy subadditivity, with zero weights retained throughout. -/
theorem entropyVector_subadditive {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : Ω → ∀ i, α i) (A : Finset I) :
    entropyVector w X A ≤ ∑ i ∈ A, entropyVector w X {i} := by
  let r : ∀ i, α i → ℝ := fun i => finitePushforward w (fun x => X x i)
  have hr (i : I) (y : α i) : 0 ≤ r i y := finitePushforward_nonneg hw _ _
  have hrsum (i : I) : ∑ y, r i y = 1 := by simpa only [r, sum_finitePushforward] using hwsum
  have hs (i : I) (y : α i) : r i y = 0 → finitePushforward w (fun x => X x i) y = 0 := id
  have hKL := finiteKL_nonneg (marginalWeight_nonneg hw X A)
    (productReference_nonneg hr A) (by simpa using hwsum) (sum_productReference r hrsum A)
    (marginalWeight_productReference_support hw X r hs A)
  have heq := congrFun (relativeEntropyVector_decomposition hw X r hs) A
  have hdiag (i : I) : finiteKL (r i) (r i) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : r i y = 0 <;> simp [hy]
  change finiteKL (marginalWeight w X A) (productReference r A) = _ at heq
  change _ = (∑ i ∈ A, finiteKL (r i) (r i)) +
    ((∑ i ∈ A, entropyVector w X {i}) - entropyVector w X A) at heq
  simp only [hdiag, Finset.sum_const_zero, zero_add] at heq
  linarith

theorem entropic_subadditive {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) (A : Finset I) : h A ≤ ∑ i ∈ A, h {i} := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  exact entropyVector_subadditive hw hwsum X A

/-- Subadditivity extends to the closed conic hull, independently of the
external tight/modular decomposition input. -/
theorem almostEntropic_subadditive {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (A : Finset I) : h A ≤ ∑ i ∈ A, h {i} := by
  apply closure_minimal ?_ (isClosed_le (continuous_apply A) (by fun_prop)) hh
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact entropic_subadditive hx A
  | zero => simp
  | add x y _ _ hx hy =>
    change x A ≤ ∑ i ∈ A, x {i} at hx
    change y A ≤ ∑ i ∈ A, y {i} at hy
    change x A + y A ≤ ∑ i ∈ A, (x {i} + y {i})
    simpa only [Finset.sum_add_distrib] using add_le_add hx hy
  | smul a x _ hx =>
    change x A ≤ ∑ i ∈ A, x {i} at hx
    change (a : ℝ) * x A ≤ ∑ i ∈ A, (a : ℝ) * x {i}
    simpa only [← Finset.mul_sum] using mul_le_mul_of_nonneg_left hx a.property

theorem almostEntropic_totalCorrelation_nonneg {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (A : Finset I) : 0 ≤ totalCorrelationMap h A :=
  sub_nonneg.mpr (almostEntropic_subadditive hh A)

#print axioms relativeEntropyVector_decomposition
#print axioms entropyVector_subadditive
#print axioms almostEntropic_totalCorrelation_nonneg

end

end EntropyConesInGraphHomomorphismProfiles
