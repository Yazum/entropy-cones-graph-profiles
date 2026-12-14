import Papers.EntropyConesInGraphHomomorphismProfiles.CommonMomentBounds
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyDefinitions
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Entropy bounds for the actual common conditional law

Finite KL is the explicit uncorrected finite sum used in the manuscript.
The reference weights in the scalar estimates may have any total mass; their
positivity is stated separately from the possibly vanishing law weights.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

/-- The explicit finite relative-entropy formula, with `0 * log 0 = 0`. -/
def finiteKL (p r : Ω → ℝ) : ℝ := ∑ x, p x * Real.log (p x / r x)

/-- Second moment of the probability density with respect to positive reference
weights; the equivalent density-integral formula is proved below. -/
def relativeSecondMoment (p r : Ω → ℝ) : ℝ := ∑ x, p x ^ 2 / r x

theorem relativeSecondMoment_eq_density (p r : Ω → ℝ) :
    relativeSecondMoment p r = finiteExpectation r (fun x => (p x / r x) ^ 2) := by
  apply Finset.sum_congr rfl
  intro x _
  field_simp

/-- Finite Jensen for log; the argument needs to be positive only on the
support of the probability weights. -/
theorem finiteExpectation_log_le {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (hf : ∀ x, w x ≠ 0 → 0 < f x) :
    finiteExpectation w (fun x => Real.log (f x)) ≤ Real.log (finiteExpectation w f) := by
  let g : Ω → ℝ := fun x => if w x = 0 then 1 else f x
  have hg (x : Ω) : 0 < g x := by
    dsimp only [g]
    split_ifs with hx
    · norm_num
    · exact hf x hx
  have hh := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (w := w) (p := g) (fun x _ => hw x) hwsum (fun x _ => hg x)
  have hsum : finiteExpectation w g = finiteExpectation w f := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : w x = 0 <;> simp [g, hx]
  have hlogs : finiteExpectation w (fun x => Real.log (g x)) =
      finiteExpectation w (fun x => Real.log (f x)) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : w x = 0 <;> simp [g, hx]
  simp only [smul_eq_mul] at hh
  change finiteExpectation w (fun x => Real.log (g x)) ≤ Real.log (finiteExpectation w g) at hh
  simpa only [hsum, hlogs] using hh

private theorem klTerm_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupport : b = 0 → a = 0) : a - b ≤ a * Real.log (a / b) := by
  by_cases hb0 : b = 0
  · simp [hb0, hsupport hb0]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  calc
    a - b = b * (a / b - 1) := by field_simp
    _ ≤ b * ((a / b) * Real.log (a / b)) :=
      mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg ha hb)) hb
    _ = a * Real.log (a / b) := by field_simp

/-- Gibbs' inequality for finite probability laws, retaining zero reference
weights whenever the first law has the corresponding zero weights. -/
theorem finiteKL_nonneg {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hpsum : ∑ x, p x = 1) (hrsum : ∑ x, r x = 1)
    (hsupport : ∀ x, r x = 0 → p x = 0) : 0 ≤ finiteKL p r := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => klTerm_ge_sub (hp x) (hr x) (hsupport x))
  simpa only [Finset.sum_sub_distrib, hpsum, hrsum, sub_self, finiteKL] using hh

theorem relativeSecondMoment_pos {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hpsum : ∑ x, p x = 1) (hr : ∀ x, 0 < r x) : 0 < relativeSecondMoment p r := by
  have hsum : 0 < ∑ x, p x := by rw [hpsum]; norm_num
  obtain ⟨x, hx, hpx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hp x)).mp hsum
  exact (Finset.sum_pos_iff_of_nonneg (fun x _ => div_nonneg (sq_nonneg _) (hr x).le)).mpr
    ⟨x, hx, div_pos (sq_pos_of_pos hpx) (hr x)⟩

theorem finiteKL_le_log_secondMoment {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hpsum : ∑ x, p x = 1) (hr : ∀ x, 0 < r x) :
    finiteKL p r ≤ Real.log (relativeSecondMoment p r) := by
  have hh := finiteExpectation_log_le hp hpsum (f := fun x => p x / r x)
    (fun x hx => div_pos (lt_of_le_of_ne (hp x) (Ne.symm hx)) (hr x))
  have hsum : finiteExpectation p (fun x => p x / r x) = relativeSecondMoment p r := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  exact hh.trans_eq (congrArg Real.log hsum)

theorem referenceMass_support_pos {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hpsum : ∑ x, p x = 1) (hr : ∀ x, 0 < r x) :
    0 < finiteMass r (Finset.univ.filter fun x => p x ≠ 0) := by
  have hsum : 0 < ∑ x, p x := by rw [hpsum]; norm_num
  obtain ⟨x, hx, hpx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hp x)).mp hsum
  exact (Finset.sum_pos_iff_of_nonneg (fun x _ => (hr x).le)).mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hpx.ne'⟩, hr x⟩

/-- Relative entropy is at least minus the log reference mass of its support.
The reference weights need not have total mass one. -/
theorem finiteKL_support_lower {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hpsum : ∑ x, p x = 1) (hr : ∀ x, 0 < r x) :
    -Real.log (finiteMass r (Finset.univ.filter fun x => p x ≠ 0)) ≤ finiteKL p r := by
  have hh := finiteExpectation_log_le hp hpsum (f := fun x => r x / p x)
    (fun x hx => div_pos (hr x) (lt_of_le_of_ne (hp x) (Ne.symm hx)))
  have hlog (x : Ω) : Real.log (r x / p x) = -Real.log (p x / r x) := by
    rw [← inv_div, Real.log_inv]
  have hleft : finiteExpectation p (fun x => Real.log (r x / p x)) = -finiteKL p r := by
    simp only [finiteExpectation, hlog, mul_neg, Finset.sum_neg_distrib, finiteKL]
  have hright : finiteExpectation p (fun x => r x / p x) =
      finiteMass r (Finset.univ.filter fun x => p x ≠ 0) := by
    simp only [finiteExpectation, finiteMass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : p x = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, if_true]
      field_simp
  rw [hleft, hright] at hh
  linarith

/-- A lower bound for the original density on the new law's support gives a
relative-entropy lower bound for that new law. -/
theorem finiteKL_lower_of_density_lower {p q r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) (hr : ∀ x, 0 < r x)
    {a : ℝ} (ha : 0 < a) (hlower : ∀ x, q x ≠ 0 → a * r x ≤ p x) :
    Real.log a ≤ finiteKL q r := by
  let S := Finset.univ.filter fun x => q x ≠ 0
  have hb : finiteMass r S ≤ 1 / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ = ∑ x ∈ S, a * r x := by rw [mul_comm]; exact Finset.mul_sum ..
      _ ≤ ∑ x ∈ S, p x := Finset.sum_le_sum fun x hx => hlower x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, p x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ => hp x)
      _ = 1 := hpsum
  have hbpos : 0 < finiteMass r S := referenceMass_support_pos hq hqsum hr
  calc
    Real.log a = -Real.log (1 / a) := by rw [one_div, Real.log_inv, neg_neg]
    _ ≤ -Real.log (finiteMass r S) := neg_le_neg (Real.log_le_log hbpos hb)
    _ ≤ finiteKL q r := finiteKL_support_lower hq hqsum hr

/-- The relative entropy after conditioning is controlled by the original
second moment and the conditioning probability. -/
theorem finiteKL_upper_of_le_div {p q r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) (hr : ∀ x, 0 < r x)
    {π : ℝ} (hπ : 0 < π) (hle : ∀ x, q x ≤ p x / π) :
    finiteKL q r ≤ Real.log (relativeSecondMoment p r) - 2 * Real.log π := by
  have hsecond : relativeSecondMoment q r ≤ relativeSecondMoment p r / π ^ 2 := by
    calc
      _ ≤ ∑ x, (p x ^ 2 / r x) / π ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        calc
          q x ^ 2 / r x ≤ (p x / π) ^ 2 / r x :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (hq x) (hle x) 2) (hr x).le
          _ = _ := by rw [div_pow]; ring
      _ = _ := by rw [← Finset.sum_div]; rfl
  calc
    finiteKL q r ≤ Real.log (relativeSecondMoment q r) := finiteKL_le_log_secondMoment hq hqsum hr
    _ ≤ Real.log (relativeSecondMoment p r / π ^ 2) :=
      Real.log_le_log (relativeSecondMoment_pos hq hqsum hr) hsecond
    _ = _ := by
      rw [Real.log_div (relativeSecondMoment_pos hp hpsum hr).ne' (pow_ne_zero _ hπ.ne'), Real.log_pow]
      norm_num

@[simp] theorem finiteKL_one (p : Ω → ℝ) : finiteKL p (fun _ => 1) = -finiteEntropy p := by
  simp only [finiteKL, div_one, finiteEntropy, Real.negMulLog, ← Finset.sum_neg_distrib,
    neg_neg, neg_mul]

omit [Fintype Ξ] in
/-- Actual pushforward masses under the conditional law satisfy the same
pointwise domination by `1 / P(E)` as the original weights. -/
theorem conditionedPushforward_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E : Finset Ω} (hE : 0 < finiteMass w E) (X : Ω → Ξ) (y : Ξ) :
    finitePushforward (conditionedWeight w E) X y ≤ finitePushforward w X y / finiteMass w E := by
  simp only [finitePushforward, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : X x = y
  · simp only [hx, if_true]
    exact conditionedWeight_le hw hE x
  · simp only [hx, if_false, zero_div, le_refl]

omit [Fintype Ξ] in
/-- Positivity of a true pushforward is witnessed by an atom of its fiber. -/
theorem finitePushforward_pos_iff {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (y : Ξ) :
    0 < finitePushforward w X y ↔ ∃ x, X x = y ∧ 0 < w x := by
  unfold finitePushforward
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by split_ifs <;> simp_all)]
  constructor
  · rintro ⟨x, _, hx⟩
    by_cases hxy : X x = y
    · exact ⟨x, hxy, by simpa only [if_pos hxy] using hx⟩
    · simp only [if_neg hxy, lt_self_iff_false] at hx
  · rintro ⟨x, hxy, hx⟩
    exact ⟨x, Finset.mem_univ _, by simpa only [if_pos hxy] using hx⟩

#print axioms finiteKL_nonneg
#print axioms finiteKL_lower_of_density_lower
#print axioms finiteKL_upper_of_le_div

omit [Fintype Ξ] in
/-- A nonzero conditional marginal atom comes from the same common event. -/
theorem conditionedPushforward_support {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E : Finset Ω} (hE : 0 < finiteMass w E) (X : Ω → Ξ) (y : Ξ)
    (hy : finitePushforward (conditionedWeight w E) X y ≠ 0) :
    ∃ x ∈ E, X x = y := by
  have hq := conditionedWeight_nonneg hw hE
  have hypos : 0 < finitePushforward (conditionedWeight w E) X y :=
    lt_of_le_of_ne (finitePushforward_nonneg hq X y) (Ne.symm hy)
  obtain ⟨x, hxy, hx⟩ := (finitePushforward_pos_iff hq X y).mp hypos
  exact ⟨x, ((conditionedWeight_support hE x).mp hx.ne').1, hxy⟩

variable {α : I → Type*} [∀ i, Fintype (α i)]

/-- The actual second density moment of each finite observation. -/
def observationSecondMoment (w : Ω → ℝ) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (i : I) : ℝ := relativeSecondMoment (finitePushforward w (X i)) (r i)

/-- The mean-one random factors of the manuscript, evaluated on the common
sample space. -/
def observationFactor (w : Ω → ℝ) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (i : I) (x : Ω) : ℝ :=
  finitePushforward w (X i) (X i x) / (r i (X i x) * observationSecondMoment w X r i)

theorem observationSecondMoment_pos {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (i : I) : 0 < observationSecondMoment w X r i :=
  relativeSecondMoment_pos (finitePushforward_nonneg hw (X i))
    (by simpa only [sum_finitePushforward] using hwsum) (hr i)

theorem observationFactor_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (i : I) (x : Ω) : 0 ≤ observationFactor w X r i x :=
  div_nonneg (finitePushforward_nonneg hw (X i) (X i x))
    (mul_nonneg (hr i _).le (observationSecondMoment_pos hw hwsum X r hr i).le)

theorem observationFactor_pos_on_support {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (i : I) (x : Ω) (hx : w x ≠ 0) :
    0 < observationFactor w X r i x := by
  apply div_pos
  · exact lt_of_lt_of_le (lt_of_le_of_ne (hw x) (Ne.symm hx)) (le_finitePushforward hw (X i) x)
  · exact mul_pos (hr i _) (observationSecondMoment_pos hw hwsum X r hr i)

theorem observationFactor_expectation {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (i : I) :
    finiteExpectation w (observationFactor w X r i) = 1 := by
  let p := finitePushforward w (X i)
  let Q := observationSecondMoment w X r i
  have hQ : 0 < Q := observationSecondMoment_pos hw hwsum X r hr i
  change (∑ x, w x * (p (X i x) / (r i (X i x) * Q))) = 1
  rw [← finitePushforward_expectation w (X i) (fun y => p y / (r i y * Q))]
  calc
    _ = relativeSecondMoment p (r i) / Q := by
      rw [relativeSecondMoment, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      change p y * (p y / (r i y * Q)) = (p y ^ 2 / r i y) / Q
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = 1 := div_self hQ.ne'

theorem observationProduct_expectation_pos [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (hr : ∀ i y, 0 < r i y) :
    0 < finiteExpectation w (fun x => ∏ i, observationFactor w X r i x) :=
  finiteExpectation_pos_of_pos_on_support hw hwsum
    (fun x => Finset.prod_nonneg fun i _ => observationFactor_nonneg hw hwsum X r hr i x)
    (fun x hx => Finset.prod_pos fun i _ => observationFactor_pos_on_support hw hwsum X r hr i x hx)

/-- The additive lower-error constant before taking independent powers. -/
def commonEntropyConstant (m : ℕ) : ℝ :=
  Real.log 2 + ((m : ℝ) - 1) * Real.log (8 * (m : ℝ))

private theorem log_common_density_lower (m : ℕ) (hm : 0 < m)
    {B Q Δ : ℝ} (hB : 0 < B) (hQ : 0 < Q) :
    Real.log Q - (((m : ℝ) - 1) * Δ - Real.log B) - commonEntropyConstant m =
      Real.log (Q * (B / (2 * (8 * (m : ℝ) * Real.exp Δ) ^ (m - 1)))) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hC : 0 < 8 * (m : ℝ) * Real.exp Δ := by positivity
  have hD : 0 < 2 * (8 * (m : ℝ) * Real.exp Δ) ^ (m - 1) := by positivity
  have hlogC : Real.log (8 * (m : ℝ) * Real.exp Δ) = Real.log (8 * (m : ℝ)) + Δ := by
    rw [Real.log_mul (by positivity : 8 * (m : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  rw [Real.log_mul hQ.ne' (div_pos hB hD).ne', Real.log_div hB.ne' hD.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hC.ne'), Real.log_pow, hlogC,
    Nat.cast_sub (by omega : 1 ≤ m)]
  dsimp only [commonEntropyConstant]
  push_cast
  ring

/-- The same actual conditional law simultaneously satisfies all the finite
relative-entropy bounds in the one-copy proof of `lem:common`.

No positivity is imposed on the joint law. Only the reference weights are
strictly positive. They need not be normalized for this scalar estimate. -/
theorem common_conditioned_KL_bounds [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : ∀ i, Ω → α i) (r : ∀ i, α i → ℝ) (hr : ∀ i y, 0 < r i y)
    (hI : 0 < Fintype.card I) :
    ∃ E : Finset Ω,
      Real.exp (-momentGap w (observationFactor w X r)) / 8 ≤ finiteMass w E ∧
      0 < finiteMass w E ∧ ∀ i,
        Real.log (observationSecondMoment w X r i) - momentPenaltyU w (observationFactor w X r) -
            commonEntropyConstant (Fintype.card I) ≤
          finiteKL (finitePushforward (conditionedWeight w E) (X i)) (r i) ∧
        finiteKL (finitePushforward (conditionedWeight w E) (X i)) (r i) ≤
          Real.log (observationSecondMoment w X r i) + momentPenaltyV w (observationFactor w X r) +
            2 * Real.log 8 := by
  let Z := observationFactor w X r
  let B := finiteExpectation w (fun x => ∏ i, Z i x)
  let Δ := momentGap w Z
  let C := 8 * (Fintype.card I : ℝ) * Real.exp Δ
  have hB : 0 < B := observationProduct_expectation_pos hw hwsum X r hr
  have hC : 0 < C := by
    dsimp only [C]
    have hm : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hI
    positivity
  have hL : 0 < B / (2 * C ^ (Fintype.card I - 1)) := by positivity
  obtain ⟨E, hπbound, hE, hbounds⟩ := common_event_exp_bounds hw hwsum Z
    (observationFactor_nonneg hw hwsum X r hr)
    (observationFactor_expectation hw hwsum X r hr) hI hB
  refine ⟨E, hπbound, hE, ?_⟩
  intro i
  let p := finitePushforward w (X i)
  let q := finitePushforward (conditionedWeight w E) (X i)
  let Q := observationSecondMoment w X r i
  have hp : ∀ y, 0 ≤ p y := finitePushforward_nonneg hw (X i)
  have hq : ∀ y, 0 ≤ q y := finitePushforward_nonneg (conditionedWeight_nonneg hw hE) (X i)
  have hpsum : ∑ y, p y = 1 := by simpa only [p, sum_finitePushforward] using hwsum
  have hqsum : ∑ y, q y = 1 := by
    simpa only [q, sum_finitePushforward] using conditionedWeight_sum hE
  have hQ : 0 < Q := observationSecondMoment_pos hw hwsum X r hr i
  constructor
  · have hlower (y : α i) (hy : q y ≠ 0) :
        (Q * (B / (2 * C ^ (Fintype.card I - 1)))) * r i y ≤ p y := by
      obtain ⟨x, hxE, hxy⟩ := conditionedPushforward_support hw hE (X i) y hy
      have hx := ((hbounds x hxE).2 i).1
      change B / (2 * C ^ (Fintype.card I - 1)) ≤ Z i x at hx
      change B / (2 * C ^ (Fintype.card I - 1)) ≤ p (X i x) / (r i (X i x) * Q) at hx
      rw [hxy] at hx
      have hh := (le_div_iff₀ (mul_pos (hr i y) hQ)).mp hx
      nlinarith
    have hh := finiteKL_lower_of_density_lower hp hq hpsum hqsum (hr i) (mul_pos hQ hL) hlower
    have hlog := log_common_density_lower (Fintype.card I) hI (Δ := Δ) hB hQ
    change Real.log Q - momentPenaltyU w Z - commonEntropyConstant (Fintype.card I) ≤ finiteKL q (r i)
    rw [momentPenaltyU]
    exact hlog.trans_le hh
  · have hh := finiteKL_upper_of_le_div hp hq hpsum hqsum (hr i) hE
      (conditionedPushforward_le hw hE (X i))
    have hlogπ := Real.log_le_log (div_pos (Real.exp_pos (-Δ)) (by norm_num : (0 : ℝ) < 8)) hπbound
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (8 : ℝ) ≠ 0), Real.log_exp] at hlogπ
    change finiteKL q (r i) ≤ Real.log Q + 2 * Δ + 2 * Real.log 8
    change finiteKL q (r i) ≤ Real.log Q - 2 * Real.log (finiteMass w E) at hh
    linarith

/-- Shannon entropy intervals for the very same common conditional law, using
counting reference weights. Thus the normalized factors are exactly `p/s`. -/
theorem common_conditioned_entropy_bounds [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : ∀ i, Ω → α i) (hI : 0 < Fintype.card I) :
    let r : ∀ i, α i → ℝ := fun _ _ => 1
    ∃ E : Finset Ω,
      Real.exp (-momentGap w (observationFactor w X r)) / 8 ≤ finiteMass w E ∧
      0 < finiteMass w E ∧ ∀ i,
        -Real.log (observationSecondMoment w X r i) - momentPenaltyV w (observationFactor w X r) -
            2 * Real.log 8 ≤ finiteEntropy (finitePushforward (conditionedWeight w E) (X i)) ∧
        finiteEntropy (finitePushforward (conditionedWeight w E) (X i)) ≤
          -Real.log (observationSecondMoment w X r i) + momentPenaltyU w (observationFactor w X r) +
            commonEntropyConstant (Fintype.card I) := by
  let r : ∀ i, α i → ℝ := fun _ _ => 1
  obtain ⟨E, hπ, hE, hb⟩ := common_conditioned_KL_bounds hw hwsum X r (fun _ _ => by norm_num) hI
  refine ⟨E, hπ, hE, fun i => ?_⟩
  have hh := hb i
  change _ ≤ finiteKL _ (fun _ => 1) ∧ finiteKL _ (fun _ => 1) ≤ _ at hh
  rw [finiteKL_one] at hh
  constructor <;> linarith [hh.1, hh.2]

#print axioms common_conditioned_KL_bounds
#print axioms common_conditioned_entropy_bounds

end

end EntropyConesInGraphHomomorphismProfiles
