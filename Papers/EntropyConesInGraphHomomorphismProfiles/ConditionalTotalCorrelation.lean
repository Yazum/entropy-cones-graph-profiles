import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalEntropyInequalities

/-!
# Conditional total correlation and the cost of conditioning

The reference conditional independence assumption below is an exact product
identity for actual finite marginal weights. Its consequence for conditional
total correlation is derived from the proved finite KL chain rule.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ] [Fintype I]
variable {α : I → Type*} [∀ i, Fintype (α i)]

omit [Fintype Ξ] in
theorem finitePushforward_support {p r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hs : ∀ x, r x = 0 → p x = 0) (Y : Ω → Ξ) (y : Ξ) :
    finitePushforward r Y y = 0 → finitePushforward p Y y = 0 := by
  intro hy
  by_contra hpY
  have hpos := lt_of_le_of_ne (finitePushforward_nonneg hp Y y) (Ne.symm hpY)
  obtain ⟨x, hxy, hx⟩ := (finitePushforward_pos_iff hp Y y).mp hpos
  have hrx : r x ≠ 0 := fun h => hx.ne' (hs x h)
  have hh := le_finitePushforward hr Y x
  rw [hxy, hy] at hh
  exact hrx (le_antisymm hh (hr x))

omit [Fintype Ξ] in
theorem conditionalWeight_reference_support {p r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hs : ∀ x, r x = 0 → p x = 0) (Y : Ω → Ξ) (y : Ξ) (x : Ω) :
    conditionalWeight r Y y x = 0 → conditionalWeight p Y y x = 0 := by
  intro hx
  by_cases hy : finitePushforward r Y y = 0
  · rw [conditionalWeight_eq_zero_of_null Y y (finitePushforward_support hp hr hs Y y hy)]
    rfl
  unfold conditionalWeight at hx ⊢
  by_cases hxy : Y x = y
  · simp only [hxy, if_true] at hx ⊢
    rw [hs x ((div_eq_zero_iff.mp hx).resolve_right hy), zero_div]
  · simp [hxy]

/-- All conditional subset entropies, averaged with the actual law of `Y`. -/
def conditionalEntropyVector (w : Ω → ℝ) (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (A : Finset I) : ℝ := conditionalEntropy w (restrictObservation X A) Y

/-- Conditional total correlation, using the manuscript's exact subset
entropy formula in each nonnull fiber. -/
def conditionalTotalCorrelation (w : Ω → ℝ) (X : Ω → ∀ i, α i) (Y : Ω → Ξ) : ℝ :=
  ∑ y, finitePushforward w Y y * totalCorrelationMap (entropyVector (conditionalWeight w Y y) X) Finset.univ

/-- Conditional independence is the actual marginal product identity. -/
def HasConditionallyIndependentCoordinates (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (Y : Ω → Ξ) : Prop :=
  ∀ y, finitePushforward w Y y ≠ 0 →
    marginalWeight (conditionalWeight w Y y) X Finset.univ =
      productReference (fun i => finitePushforward (conditionalWeight w Y y) (fun x => X x i)) Finset.univ

/-- Total correlation is controlled by KL to any product reference that
supports the law. -/
theorem totalCorrelation_le_product_KL {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 ≤ r i y) (hrsum : ∀ i, ∑ y, r i y = 1)
    (hs : ∀ i y, r i y = 0 → finitePushforward p (fun x => X x i) y = 0) :
    totalCorrelationMap (entropyVector p X) Finset.univ ≤
      finiteKL (marginalWeight p X Finset.univ) (productReference r Finset.univ) := by
  have heq := congrFun (relativeEntropyVector_decomposition hp X r hs) Finset.univ
  change _ = (∑ i, finiteKL (finitePushforward p (fun x => X x i)) (r i)) +
    totalCorrelationMap (entropyVector p X) Finset.univ at heq
  change _ ≤ relativeEntropyVector p X r Finset.univ
  rw [heq]
  apply le_add_of_nonneg_left
  exact Finset.sum_nonneg fun i _ => finiteKL_nonneg (finitePushforward_nonneg hp _) (hr i)
    (by simpa using hpsum) (hrsum i) (hs i)

/-- The chain-rule KL budget bounds conditional total correlation relative to
any law whose conditional coordinate marginals actually form a product. -/
theorem conditionalTotalCorrelation_le_KL {p r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hpsum : ∑ x, p x = 1) (hrsum : ∑ x, r x = 1)
    (hs : ∀ x, r x = 0 → p x = 0)
    (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hind : HasConditionallyIndependentCoordinates r X Y) :
    conditionalTotalCorrelation p X Y ≤ finiteKL p r := by
  have hterm (y : Ξ) :
      finitePushforward p Y y * totalCorrelationMap (entropyVector (conditionalWeight p Y y) X) Finset.univ ≤
      finitePushforward p Y y * finiteKL (conditionalWeight p Y y) (conditionalWeight r Y y) := by
    by_cases hy : finitePushforward p Y y = 0
    · simp [hy]
    have hry : finitePushforward r Y y ≠ 0 := fun h => hy (finitePushforward_support hp hr hs Y y h)
    have hpcond := conditionalWeight_nonneg hp Y y
    have hrcond := conditionalWeight_nonneg hr Y y
    have hscond := conditionalWeight_reference_support hp hr hs Y y
    apply mul_le_mul_of_nonneg_left _ (finitePushforward_nonneg hp Y y)
    calc
      _ ≤ finiteKL (marginalWeight (conditionalWeight p Y y) X Finset.univ)
          (productReference (fun i => finitePushforward (conditionalWeight r Y y) (fun x => X x i)) Finset.univ) :=
        totalCorrelation_le_product_KL hpcond (conditionalWeight_sum Y y hy) X _
          (fun i => finitePushforward_nonneg hrcond (fun x => X x i))
          (fun i => by simpa only [sum_finitePushforward] using conditionalWeight_sum Y y hry)
          (fun i => finitePushforward_support hpcond hrcond hscond (fun x => X x i))
      _ = finiteKL (marginalWeight (conditionalWeight p Y y) X Finset.univ)
          (marginalWeight (conditionalWeight r Y y) X Finset.univ) := by rw [hind y hry]
      _ ≤ _ := finiteKL_pushforward_le hpcond hrcond hscond (restrictObservation X Finset.univ)
  have hmarg : 0 ≤ finiteKL (finitePushforward p Y) (finitePushforward r Y) :=
    finiteKL_nonneg (finitePushforward_nonneg hp Y) (finitePushforward_nonneg hr Y)
      (by simpa using hpsum) (by simpa using hrsum) (finitePushforward_support hp hr hs Y)
  calc
    conditionalTotalCorrelation p X Y ≤
        ∑ y, finitePushforward p Y y * finiteKL (conditionalWeight p Y y) (conditionalWeight r Y y) :=
      Finset.sum_le_sum fun y _ => hterm y
    _ ≤ finiteKL p r := by rw [finiteKL_chain hp hr hs Y]; linarith

/-- Applied to one genuine conditioning event, the budget is `-log P(E)`. -/
theorem conditionalTotalCorrelation_conditioned_le {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hind : HasConditionallyIndependentCoordinates w X Y) {E : Finset Ω}
    (hE : 0 < finiteMass w E) :
    conditionalTotalCorrelation (conditionedWeight w E) X Y ≤ -Real.log (finiteMass w E) := by
  rw [← finiteKL_conditionedWeight hE]
  apply conditionalTotalCorrelation_le_KL (conditionedWeight_nonneg hw hE) hw
    (conditionedWeight_sum hE) hwsum _ X Y hind
  intro x hx
  simp [conditionedWeight, hx]

/-- The conditional total-correlation definition agrees with the sum of
conditional singleton entropies minus the full conditional entropy. -/
theorem conditionalTotalCorrelation_eq (w : Ω → ℝ) (X : Ω → ∀ i, α i) (Y : Ω → Ξ) :
    conditionalTotalCorrelation w X Y =
      (∑ i, conditionalEntropyVector w X Y {i}) - conditionalEntropyVector w X Y Finset.univ := by
  unfold conditionalTotalCorrelation conditionalEntropyVector conditionalEntropy
  simp only [totalCorrelationMap_apply, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

omit [Fintype I] in
/-- Conditional subadditivity, including zero conditioning masses. -/
theorem conditionalEntropyVector_subadditive {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (Y : Ω → Ξ) (A : Finset I) :
    conditionalEntropyVector w X Y A ≤ ∑ i ∈ A, conditionalEntropyVector w X Y {i} := by
  unfold conditionalEntropyVector conditionalEntropy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.mul_sum]
  by_cases hy : finitePushforward w Y y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left
    (entropyVector_subadditive (conditionalWeight_nonneg hw Y y) (conditionalWeight_sum Y y hy) X A)
    (finitePushforward_nonneg hw Y y)

/-- The deletion-entropy bound used in the source: the excess of the full
conditional entropy over the sum of last increments is at most `(p-1) T`. -/
theorem conditionalEntropyVector_deletion_bound {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (Y : Ω → Ξ) :
    conditionalEntropyVector w X Y Finset.univ ≤
      (∑ i, (conditionalEntropyVector w X Y Finset.univ -
        conditionalEntropyVector w X Y (Finset.univ.erase i))) +
      ((Fintype.card I : ℝ) - 1) * conditionalTotalCorrelation w X Y := by
  let C := conditionalEntropyVector w X Y
  have heach (i : I) : (∑ j ∈ Finset.univ.erase i, C {j}) = (∑ j, C {j}) - C {i} :=
    eq_sub_iff_add_eq.mpr (Finset.sum_erase_add Finset.univ (fun j => C {j}) (Finset.mem_univ i))
  have hrest : (∑ i, C (Finset.univ.erase i)) ≤
      ((Fintype.card I : ℝ) - 1) * (∑ i, C {i}) := by
    calc
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, C {j} :=
        Finset.sum_le_sum fun i _ => conditionalEntropyVector_subadditive hw X Y (Finset.univ.erase i)
      _ = _ := by
        simp only [heach, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  rw [conditionalTotalCorrelation_eq]
  change C Finset.univ ≤ (∑ i, (C Finset.univ - C (Finset.univ.erase i))) +
    ((Fintype.card I : ℝ) - 1) * ((∑ i, C {i}) - C Finset.univ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith
#print axioms conditionalTotalCorrelation_le_KL
#print axioms conditionalTotalCorrelation_conditioned_le
#print axioms conditionalEntropyVector_subadditive
#print axioms conditionalEntropyVector_deletion_bound

end

end EntropyConesInGraphHomomorphismProfiles

