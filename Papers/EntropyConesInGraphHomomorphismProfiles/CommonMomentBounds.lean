import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Finite common-moment estimates

The finite probability weights may vanish. Positivity of the reference measure
used later to normalize a graph kernel is a separate hypothesis.

Source: the two moment penalties and the common event in `lem:common` of the
2026-11-26 English manuscript, Entropy Cones in Graph Homomorphism Profiles.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

variable {Ω I : Type*} [Fintype Ω]

/-- Expectation with respect to finite real weights. Probability assumptions are
stated on the lemmas, rather than included in a new probability structure. -/
def finiteExpectation (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

/-- The mass of a finite event. -/
def finiteMass (w : Ω → ℝ) (s : Finset Ω) : ℝ := ∑ x ∈ s, w x

theorem finiteExpectation_nonneg {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ finiteExpectation w f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)

theorem finiteExpectation_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hfg : ∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)

@[simp] theorem finiteExpectation_const (w : Ω → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    finiteExpectation w (fun _ => c) = c := by
  simp only [finiteExpectation, ← Finset.sum_mul, hw, one_mul]

theorem finiteExpectation_add (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x + g x) =
      finiteExpectation w f + finiteExpectation w g := by
  simp only [finiteExpectation, mul_add, Finset.sum_add_distrib]

theorem finiteExpectation_const_mul (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => c * f x) = c * finiteExpectation w f := by
  simp only [finiteExpectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype Ω] in theorem finiteMass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset Ω) :
    0 ≤ finiteMass w s := Finset.sum_nonneg fun x _ => hw x

omit [Fintype Ω] in theorem finiteMass_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {s t : Finset Ω} (hst : s ⊆ t) : finiteMass w s ≤ finiteMass w t :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun x _ _ => hw x)

@[simp] theorem finiteMass_filter (w : Ω → ℝ) (p : Ω → Prop) [DecidablePred p] :
    finiteMass w (Finset.univ.filter p) = finiteExpectation w (fun x => if p x then 1 else 0) := by
  simp only [finiteMass, finiteExpectation, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- Weighted Cauchy--Schwarz, retaining zero weights. -/
theorem finiteExpectation_sq_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (f : Ω → ℝ) :
    finiteExpectation w f ^ 2 ≤ finiteExpectation w (fun x => f x ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * f x) (f := w) (g := fun x => w x * f x ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by nlinarith [sq_nonneg (w x * f x)])
  simpa only [hwsum, one_mul, finiteExpectation] using h

/-- The finite Markov bound for the strict upper-tail event. -/
theorem finiteMass_gt_le {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    finiteMass w (Finset.univ.filter fun x => a < f x) ≤ finiteExpectation w f / a := by
  classical
  apply (le_div_iff₀ ha).mpr
  rw [finiteMass_filter, mul_comm, ← finiteExpectation_const_mul]
  apply finiteExpectation_mono hw
  intro x
  split_ifs with hx
  · simpa using hx.le
  · simpa using hf x

/-- Paley--Zygmund at half the mean, in a form with no square roots. -/
theorem halfMean_event_mass_ge {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1)
    (hmean : 0 < finiteExpectation w f) :
    finiteExpectation w f ^ 2 / (4 * finiteExpectation w (fun x => f x ^ 2)) ≤
      finiteMass w (Finset.univ.filter fun x => finiteExpectation w f / 2 ≤ f x) := by
  classical
  let s := Finset.univ.filter fun x => finiteExpectation w f / 2 ≤ f x
  let a := ∑ x ∈ s, w x * f x
  have ha : finiteExpectation w f / 2 ≤ a := by
    have hh : finiteExpectation w f ≤ a + finiteExpectation w f / 2 := by
      calc
        _ ≤ finiteExpectation w (fun x =>
            (if x ∈ s then f x else 0) + finiteExpectation w f / 2) := by
          apply finiteExpectation_mono hw
          intro x
          by_cases hx : x ∈ s
          · simp only [hx, if_pos]
            linarith
          · have hx' : f x < finiteExpectation w f / 2 := by simpa [s] using hx
            simpa only [if_neg hx, zero_add] using hx'.le
        _ = a + finiteExpectation w f / 2 := by
          rw [finiteExpectation_add, finiteExpectation_const w hwsum]
          congr 1
          simp only [finiteExpectation, a, s, Finset.sum_filter, Finset.mem_filter,
            Finset.mem_univ, true_and, mul_ite, mul_zero]
          rfl
    linarith
  have hsq : a ^ 2 ≤ finiteMass w s * finiteExpectation w (fun x => f x ^ 2) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun x => w x * f x) (f := w) (g := fun x => w x * f x ^ 2)
      (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
      (fun x _ => by nlinarith [sq_nonneg (w x * f x)])
    have hsub : (∑ x ∈ s, w x * f x ^ 2) ≤ finiteExpectation w (fun x => f x ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun x _ _ => mul_nonneg (hw x) (sq_nonneg _))
    exact h.trans (mul_le_mul_of_nonneg_left hsub (finiteMass_nonneg hw s))
  have hsecond : 0 < finiteExpectation w (fun x => f x ^ 2) := by
    have hcs := finiteExpectation_sq_le hw hwsum f
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < 4 * finiteExpectation w (fun x => f x ^ 2))).mpr
  change finiteExpectation w f ^ 2 ≤ finiteMass w s * (4 * finiteExpectation w (fun x => f x ^ 2))
  nlinarith [sq_nonneg (a - finiteExpectation w f / 2)]

/-- Weighted finite Hölder in interpolation form. The weights need not be
strictly positive, or even have total mass one. -/
theorem finiteExpectation_mul_rpow_le {w f g : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    finiteExpectation w (fun x => f x ^ a * g x ^ b) ≤
      finiteExpectation w f ^ a * finiteExpectation w g ^ b := by
  have hpq : Real.HolderConjugate a⁻¹ b⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha).mpr (by linarith), by simpa using hab⟩
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun x => (w x * f x) ^ a) (g := fun x => (w x * g x) ^ b) hpq
    (fun x _ => Real.rpow_nonneg (mul_nonneg (hw x) (hf x)) _)
    (fun x _ => Real.rpow_nonneg (mul_nonneg (hw x) (hg x)) _)
  have hfa (x : Ω) : ((w x * f x) ^ a) ^ a⁻¹ = w x * f x := by
    rw [← Real.rpow_mul (mul_nonneg (hw x) (hf x)), mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have hgb (x : Ω) : ((w x * g x) ^ b) ^ b⁻¹ = w x * g x := by
    rw [← Real.rpow_mul (mul_nonneg (hw x) (hg x)), mul_inv_cancel₀ hb.ne', Real.rpow_one]
  simp only [hfa, hgb, one_div, inv_inv] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Real.mul_rpow (hw x) (hf x), Real.mul_rpow (hw x) (hg x), mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg (hw x) ha.le hb.le, hab, Real.rpow_one]

omit [Fintype Ω] in
/-- Subadditivity of event mass. -/
theorem finiteMass_union_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s t : Finset Ω) : finiteMass w (s ∪ t) ≤ finiteMass w s + finiteMass w t := by
  classical
  have h : finiteMass w (s ∪ t) + finiteMass w (s ∩ t) =
      finiteMass w s + finiteMass w t := Finset.sum_union_inter
  linarith [finiteMass_nonneg hw (s ∩ t)]

omit [Fintype Ω] in
/-- The finite union bound with arbitrary nonnegative weights. -/
theorem finiteMass_biUnion_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset I) (E : I → Finset Ω) :
    finiteMass w (s.biUnion E) ≤ ∑ i ∈ s, finiteMass w (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finiteMass]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (finiteMass_union_le hw _ _).trans (add_le_add le_rfl ih)

omit [Fintype Ω] in
/-- Removing exceptional events loses at most their total mass. -/
theorem finiteMass_sub_le_sdiff {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s t : Finset Ω) : finiteMass w s - finiteMass w t ≤ finiteMass w (s \ t) := by
  classical
  have hs : s ⊆ (s \ t) ∪ t := by
    intro x hx
    by_cases hxt : x ∈ t <;> simp [hx, hxt]
  have hh := (finiteMass_mono hw hs).trans (finiteMass_union_le hw (s \ t) t)
  linarith

/-- A lower bound for one factor from a lower product bound and a common upper
bound for all the other factors. This includes a one-factor family. -/
theorem factor_lower_of_product [Fintype I] (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    {a C : ℝ} (hC : 0 < C) (hprod : a ≤ ∏ i, z i) (hupper : ∀ i, z i ≤ C) (i : I) :
    a / C ^ (Fintype.card I - 1) ≤ z i := by
  classical
  have hrest : (∏ j ∈ Finset.univ.erase i, z j) ≤ C ^ (Fintype.card I - 1) := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, C :=
        Finset.prod_le_prod (fun j _ => hz j) (fun j _ => hupper j)
      _ = _ := by simp
  apply (div_le_iff₀ (pow_pos hC _)).mpr
  have hp := mul_le_mul_of_nonneg_left hrest (hz i)
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hp
  exact hprod.trans hp

/-- The common event from `lem:common`, before introducing logarithms. It is
built for arbitrary mean-one factors with a strictly positive product mean;
no point of the probability space is required to have positive weight. -/
theorem common_event_bounds [Fintype I] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (Z : I → Ω → ℝ)
    (hZ : ∀ i x, 0 ≤ Z i x) (hmean : ∀ i, finiteExpectation w (Z i) = 1)
    (hI : 0 < Fintype.card I)
    (hprod : 0 < finiteExpectation w (fun x => ∏ i, Z i x)) :
    let B₁ := finiteExpectation w (fun x => ∏ i, Z i x)
    let B₂ := finiteExpectation w (fun x => (∏ i, Z i x) ^ 2)
    let R := B₂ / B₁ ^ 2
    let C := 8 * (Fintype.card I : ℝ) * R
    ∃ E : Finset Ω, 1 / (8 * R) ≤ finiteMass w E ∧ 0 < finiteMass w E ∧
      ∀ x ∈ E, B₁ / 2 ≤ ∏ i, Z i x ∧
        ∀ i, B₁ / (2 * C ^ (Fintype.card I - 1)) ≤ Z i x ∧ Z i x ≤ C := by
  classical
  dsimp only
  let B₁ := finiteExpectation w (fun x => ∏ i, Z i x)
  let B₂ := finiteExpectation w (fun x => (∏ i, Z i x) ^ 2)
  let R := B₂ / B₁ ^ 2
  let C := 8 * (Fintype.card I : ℝ) * R
  have hB₁ : 0 < B₁ := hprod
  have hB₂ : 0 < B₂ := by
    have hh := finiteExpectation_sq_le hw hwsum (fun x => ∏ i, Z i x)
    change B₁ ^ 2 ≤ B₂ at hh
    nlinarith
  have hR : 0 < R := div_pos hB₂ (sq_pos_of_pos hB₁)
  have hm : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hI
  have hC : 0 < C := by dsimp only [C]; positivity
  let s := Finset.univ.filter fun x => B₁ / 2 ≤ ∏ i, Z i x
  let bad (i : I) := Finset.univ.filter fun x => C < Z i x
  let badAll := Finset.univ.biUnion bad
  have hs : 1 / (4 * R) ≤ finiteMass w s := by
    have hh := halfMean_event_mass_ge hw hwsum hprod
    change B₁ ^ 2 / (4 * B₂) ≤ finiteMass w s at hh
    convert hh using 1
    dsimp only [R]
    field_simp
  have hb (i : I) : finiteMass w (bad i) ≤ 1 / C := by
    simpa only [bad, hmean i] using finiteMass_gt_le hw (hZ i) hC
  have hbad : finiteMass w badAll ≤ 1 / (8 * R) := by
    calc
      _ ≤ ∑ i, finiteMass w (bad i) := finiteMass_biUnion_le hw Finset.univ bad
      _ ≤ ∑ _i : I, 1 / C := Finset.sum_le_sum fun i _ => hb i
      _ = 1 / (8 * R) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
        field_simp
  have hE : 1 / (8 * R) ≤ finiteMass w (s \ badAll) := by
    have hh := finiteMass_sub_le_sdiff hw s badAll
    have hr : 1 / (4 * R) = 1 / (8 * R) + 1 / (8 * R) := by ring
    linarith
  refine ⟨s \ badAll, hE, lt_of_lt_of_le (by positivity) hE, ?_⟩
  intro x hx
  have hxs : B₁ / 2 ≤ ∏ i, Z i x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hu (i : I) : Z i x ≤ C := by
    have hnot := (Finset.mem_sdiff.mp hx).2
    by_contra hn
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_not_ge hn⟩⟩
  refine ⟨hxs, fun i => ⟨?_, hu i⟩⟩
  simpa only [div_div] using factor_lower_of_product (fun i => Z i x) (fun i => hZ i x)
    hC hxs hu i
theorem finiteExpectation_sum [Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ i, f i x) = ∑ i, finiteExpectation w (f i) := by
  simp only [finiteExpectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- Interpolation between the first and the `2m`-th moment when the first moment
is at most one. The case `m = 1` is retained explicitly. -/
theorem powerMoment_interpolation {w g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ x, 0 ≤ g x) (m : ℕ) (hm : 0 < m) (hfirst : finiteExpectation w g ≤ 1) :
    finiteExpectation w (fun x => g x ^ m) ^ (2 * m - 1) ≤
      finiteExpectation w (fun x => g x ^ (2 * m)) ^ (m - 1) := by
  by_cases hm1 : m = 1
  · simpa only [hm1, Nat.mul_one, Nat.add_one_sub_one, Nat.sub_self, pow_one, pow_zero]
      using hfirst
  have hm2 : 1 < m := by omega
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm2
  have hd : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hden : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  let a : ℝ := (m : ℝ) / (2 * (m : ℝ) - 1)
  let b : ℝ := ((m : ℝ) - 1) / (2 * (m : ℝ) - 1)
  have ha : 0 < a := div_pos (by linarith) hd
  have hb : 0 < b := div_pos (by linarith) hd
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [hd.ne', hden]
    ring
  have hpow (x : Ω) : g x ^ a * (g x ^ (2 * m)) ^ b = g x ^ m := by
    rw [← Real.rpow_natCast (g x) (2 * m), ← Real.rpow_mul (hg x),
      ← Real.rpow_add_of_nonneg (hg x) ha.le (mul_nonneg (Nat.cast_nonneg _) hb.le)]
    have he : a + ((2 * m : ℕ) : ℝ) * b = (m : ℝ) := by
      dsimp only [a, b]
      push_cast
      field_simp [hd.ne', hden]
      ring
    rw [he, Real.rpow_natCast]
  have hh := finiteExpectation_mul_rpow_le hw hg (fun x => pow_nonneg (hg x) (2 * m)) ha hb hab
  simp only [hpow] at hh
  have hh' : finiteExpectation w (fun x => g x ^ m) ≤
      finiteExpectation w (fun x => g x ^ (2 * m)) ^ b := by
    refine hh.trans ?_
    exact mul_le_of_le_one_left (Real.rpow_nonneg
      (finiteExpectation_nonneg hw (fun x => pow_nonneg (hg x) _)) _)
      (Real.rpow_le_one (finiteExpectation_nonneg hw hg) hfirst ha.le)
  have hraise := pow_le_pow_left₀ (finiteExpectation_nonneg hw (fun x => pow_nonneg (hg x) m))
    hh' (2 * m - 1)
  rw [← Real.rpow_mul_natCast (finiteExpectation_nonneg hw (fun x => pow_nonneg (hg x) _))] at hraise
  have he : b * ((2 * m - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    field_simp [hd.ne', hden]
  simpa only [he, Real.rpow_natCast] using hraise

/-- The moment inequality underlying the first penalty. Only the nonempty
factor family and the mean-one conditions enter this estimate. -/
theorem commonMoment_interpolation [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Z : I → Ω → ℝ) (hZ : ∀ i x, 0 ≤ Z i x)
    (hmean : ∀ i, finiteExpectation w (Z i) = 1) (hI : 0 < Fintype.card I) :
    finiteExpectation w (fun x => ∏ i, Z i x) ^ (2 * Fintype.card I - 1) ≤
      finiteExpectation w (fun x => (∏ i, Z i x) ^ 2) ^ (Fintype.card I - 1) := by
  let m := Fintype.card I
  have hm : m ≠ 0 := Nat.ne_of_gt hI
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let g : Ω → ℝ := fun x => ∏ i, Z i x ^ ((m : ℝ)⁻¹)
  have hg (x : Ω) : 0 ≤ g x := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hZ i x) _
  have hgeom (x : Ω) : g x ≤ ∑ i, (m : ℝ)⁻¹ * Z i x := by
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : I => (m : ℝ)⁻¹)
      (fun i => Z i x) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg m))
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hmR)
      (fun i _ => hZ i x)
  have hfirst : finiteExpectation w g ≤ 1 := by
    calc
      _ ≤ finiteExpectation w (fun x => ∑ i, (m : ℝ)⁻¹ * Z i x) := finiteExpectation_mono hw hgeom
      _ = ∑ i, (m : ℝ)⁻¹ * finiteExpectation w (Z i) := by
        rw [finiteExpectation_sum]
        exact Finset.sum_congr rfl (fun i _ => finiteExpectation_const_mul w (Z i) _)
      _ = 1 := by simp only [hmean, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hmR
  have hgpow (x : Ω) : g x ^ m = ∏ i, Z i x := by
    dsimp only [g]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => Real.rpow_inv_natCast_pow (hZ i x) hm)
  have hgpow2 (x : Ω) : g x ^ (2 * m) = (∏ i, Z i x) ^ 2 := by
    rw [Nat.mul_comm 2 m, pow_mul, hgpow]
  have hh := powerMoment_interpolation hw hg m hI hfirst
  simpa only [hgpow, hgpow2] using hh

/-- The source's logarithmic second-moment ratio. -/
noncomputable def momentGap [Fintype I] (w : Ω → ℝ) (Z : I → Ω → ℝ) : ℝ :=
  Real.log (finiteExpectation w (fun x => (∏ i, Z i x) ^ 2) /
    finiteExpectation w (fun x => ∏ i, Z i x) ^ 2)

noncomputable def momentPenaltyU [Fintype I] (w : Ω → ℝ) (Z : I → Ω → ℝ) : ℝ :=
  ((Fintype.card I : ℝ) - 1) * momentGap w Z -
    Real.log (finiteExpectation w (fun x => ∏ i, Z i x))

noncomputable def momentPenaltyV [Fintype I] (w : Ω → ℝ) (Z : I → Ω → ℝ) : ℝ :=
  2 * momentGap w Z

/-- Both common-moment penalties are nonnegative. The positive product mean
is automatic for marginal density factors, but is necessary for the abstract
family used here. -/
theorem commonMoment_penalties_nonneg [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (Z : I → Ω → ℝ) (hZ : ∀ i x, 0 ≤ Z i x)
    (hmean : ∀ i, finiteExpectation w (Z i) = 1) (hI : 0 < Fintype.card I)
    (hprod : 0 < finiteExpectation w (fun x => ∏ i, Z i x)) :
    0 ≤ momentPenaltyU w Z ∧ 0 ≤ momentPenaltyV w Z := by
  let B₁ := finiteExpectation w (fun x => ∏ i, Z i x)
  let B₂ := finiteExpectation w (fun x => (∏ i, Z i x) ^ 2)
  have hB₁ : 0 < B₁ := hprod
  have hcs : B₁ ^ 2 ≤ B₂ := finiteExpectation_sq_le hw hwsum _
  have hB₂ : 0 < B₂ := lt_of_lt_of_le (sq_pos_of_pos hB₁) hcs
  have hd : 0 ≤ momentGap w Z :=
    Real.log_nonneg ((le_div_iff₀ (sq_pos_of_pos hB₁)).mpr (by simpa using hcs))
  have hinterp := commonMoment_interpolation hw Z hZ hmean hI
  change B₁ ^ (2 * Fintype.card I - 1) ≤ B₂ ^ (Fintype.card I - 1) at hinterp
  have hlog := Real.log_le_log (pow_pos hB₁ _) hinterp
  rw [Real.log_pow, Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card I),
    Nat.cast_sub (by omega : 1 ≤ Fintype.card I)] at hlog
  push_cast at hlog
  have hgap : momentGap w Z = Real.log B₂ - 2 * Real.log B₁ := by
    change Real.log (B₂ / B₁ ^ 2) = _
    rw [Real.log_div hB₂.ne' (pow_ne_zero _ hB₁.ne'), Real.log_pow]
    norm_num
  constructor
  · dsimp only [momentPenaltyU]
    rw [hgap]
    change 0 ≤ ((Fintype.card I : ℝ) - 1) * (Real.log B₂ - 2 * Real.log B₁) - Real.log B₁
    nlinarith
  · exact mul_nonneg (by norm_num) hd

#print axioms common_event_bounds
#print axioms commonMoment_penalties_nonneg
/-- The common event in the manuscript's exponential notation. -/
theorem common_event_exp_bounds [Fintype I] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (Z : I → Ω → ℝ) (hZ : ∀ i x, 0 ≤ Z i x)
    (hmean : ∀ i, finiteExpectation w (Z i) = 1) (hI : 0 < Fintype.card I)
    (hprod : 0 < finiteExpectation w (fun x => ∏ i, Z i x)) :
    let B₁ := finiteExpectation w (fun x => ∏ i, Z i x)
    let C := 8 * (Fintype.card I : ℝ) * Real.exp (momentGap w Z)
    ∃ E : Finset Ω, Real.exp (-momentGap w Z) / 8 ≤ finiteMass w E ∧
      0 < finiteMass w E ∧ ∀ x ∈ E, B₁ / 2 ≤ ∏ i, Z i x ∧
        ∀ i, B₁ / (2 * C ^ (Fintype.card I - 1)) ≤ Z i x ∧ Z i x ≤ C := by
  let B₁ := finiteExpectation w (fun x => ∏ i, Z i x)
  let B₂ := finiteExpectation w (fun x => (∏ i, Z i x) ^ 2)
  have hB₂ : 0 < B₂ := lt_of_lt_of_le (sq_pos_of_pos hprod)
    (finiteExpectation_sq_le hw hwsum _)
  have hR : 0 < B₂ / B₁ ^ 2 := div_pos hB₂ (sq_pos_of_pos hprod)
  have hexp : Real.exp (momentGap w Z) = B₂ / B₁ ^ 2 := Real.exp_log hR
  have hneg : Real.exp (-momentGap w Z) / 8 = 1 / (8 * (B₂ / B₁ ^ 2)) := by
    rw [Real.exp_neg, hexp]
    ring
  dsimp only
  rw [hneg, hexp]
  exact common_event_bounds hw hwsum Z hZ hmean hI hprod

/-- Zero expectation detects zero values only on the support of the weights. -/
theorem finiteExpectation_eq_zero_iff {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) :
    finiteExpectation w f = 0 ↔ ∀ x, w x ≠ 0 → f x = 0 := by
  rw [finiteExpectation, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hw x) (hf x))]
  constructor
  · intro h x hx
    exact (mul_eq_zero.mp (h x (Finset.mem_univ _))).resolve_left hx
  · intro h x _
    by_cases hx : w x = 0
    · simp only [hx, zero_mul]
    · simp only [h x hx, mul_zero]

/-- Full support is used only for a reference measure, when pointwise vanishing
of a nonnegative zero-mass kernel is required. -/
theorem finiteExpectation_eq_zero_iff_of_pos {w f : Ω → ℝ} (hw : ∀ x, 0 < w x)
    (hf : ∀ x, 0 ≤ f x) : finiteExpectation w f = 0 ↔ ∀ x, f x = 0 := by
  rw [finiteExpectation_eq_zero_iff (fun x => (hw x).le) hf]
  exact ⟨fun h x => h x (hw x).ne', fun h x _ => h x⟩

theorem finiteExpectation_pos_of_pos_on_support {w f : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1) (hf : ∀ x, 0 ≤ f x)
    (hpos : ∀ x, w x ≠ 0 → 0 < f x) : 0 < finiteExpectation w f := by
  have hsum : 0 < ∑ x, w x := by rw [hwsum]; norm_num
  obtain ⟨x, hx, hwx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hw x)).mp hsum
  exact (Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (hw x) (hf x))).mpr
    ⟨x, hx, mul_pos hwx (hpos x hwx.ne')⟩

/-- The actual finite conditional law used before tensor powers. -/
noncomputable def conditionedWeight (w : Ω → ℝ) (E : Finset Ω) (x : Ω) : ℝ :=
  (if x ∈ E then w x else 0) / finiteMass w E

omit [Fintype Ω] in theorem conditionedWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E : Finset Ω} (hE : 0 < finiteMass w E) (x : Ω) : 0 ≤ conditionedWeight w E x := by
  unfold conditionedWeight
  apply div_nonneg _ hE.le
  split_ifs
  · exact hw x
  · exact le_rfl

theorem conditionedWeight_sum {w : Ω → ℝ} {E : Finset Ω} (hE : 0 < finiteMass w E) :
    ∑ x, conditionedWeight w E x = 1 := by
  have hs : (∑ x, if x ∈ E then w x else 0) = finiteMass w E := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, finiteMass]
  simp only [conditionedWeight, ← Finset.sum_div, hs, div_self hE.ne']

omit [Fintype Ω] in theorem conditionedWeight_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E : Finset Ω} (hE : 0 < finiteMass w E) (x : Ω) :
    conditionedWeight w E x ≤ w x / finiteMass w E := by
  apply div_le_div_of_nonneg_right _ hE.le
  split_ifs <;> simp [hw x]

omit [Fintype Ω] in
/-- Conditioning increases every marginal/event mass by at most `1 / P(E)`. -/
theorem conditionedWeight_mass_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E : Finset Ω} (hE : 0 < finiteMass w E) (s : Finset Ω) :
    finiteMass (conditionedWeight w E) s ≤ finiteMass w s / finiteMass w E := by
  simp only [finiteMass, Finset.sum_div]
  exact Finset.sum_le_sum fun x _ => conditionedWeight_le hw hE x

omit [Fintype Ω] in theorem conditionedWeight_support {w : Ω → ℝ} {E : Finset Ω} (hE : 0 < finiteMass w E)
    (x : Ω) : conditionedWeight w E x ≠ 0 ↔ x ∈ E ∧ w x ≠ 0 := by
  by_cases hx : x ∈ E <;> simp [conditionedWeight, hx, hE.ne']

#print axioms common_event_exp_bounds
#print axioms conditionedWeight_sum
end EntropyConesInGraphHomomorphismProfiles
