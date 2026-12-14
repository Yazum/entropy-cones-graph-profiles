import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From critical value estimates to an effective gap

The critical point estimate rules out a minimum with a prescribed level T
once the coefficient of the square exceeds the bound at that level. Maximizing
the quotient (T - penalty) / f² on the compact sublevel set would produce
exactly such a minimum if that set had no zero.
-/

namespace RealElimination.RealFormula

variable {I : Type} [Fintype I]

noncomputable def pen (D : ℕ) (x : I → ℝ) : ℝ := ∑ i, (x i)^D

noncomputable def cost (f : (I → ℝ) → ℝ) (D : ℕ) (k : ℝ) (x : I → ℝ) : ℝ :=
  k * (f x)^2 + pen D x

namespace Gap

variable {D : ℕ} {f : (I → ℝ) → ℝ} {C : ℕ}

theorem continuous_pen : Continuous (pen D : (I → ℝ) → ℝ) := by
  unfold pen
  fun_prop

theorem coordinate_bound (hd : 0 < D) (he : Even D)
    {T : ℝ} (hT : 1 ≤ T) {x : I → ℝ} (hx : pen D x ≤ T) (i : I) : |x i| ≤ T := by
  rcases le_total |x i| 1 with h | h
  · exact h.trans hT
  refine (le_self_pow₀ h hd.ne').trans ?_
  rw [he.pow_abs]
  exact (Finset.single_le_sum (f := fun j => (x j)^D)
    (fun j _ => he.pow_nonneg (x j)) (Finset.mem_univ i)).trans hx

theorem compact (hd : 0 < D) (he : Even D) {T : ℝ} (hT : 1 ≤ T) :
    IsCompact {x : I → ℝ | pen D x ≤ T} := by
  refine (isCompact_Icc (a := fun _ : I => -T) (b := fun _ => T)).of_isClosed_subset
    (isClosed_le continuous_pen continuous_const) ?_
  intro x hx
  have hb (i : I) := abs_le.mp (coordinate_bound hd he hT hx i)
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

theorem pen_le_cost (f : (I → ℝ) → ℝ) (D : ℕ) {k : ℝ} (hk : 0 ≤ k) (x : I → ℝ) :
    pen D x ≤ cost f D k x :=
  le_add_of_nonneg_left (mul_nonneg hk (sq_nonneg _))

/-- An inexpensive point at a sufficiently large multiplier forces a zero
in the penalty sublevel set. -/
theorem sublevel (hf : Continuous f) (hd : 0 < D) (he : Even D)
    (hcrit : ∀ (k : ℝ) (x : I → ℝ), 0 < k → (∀ z, cost f D k x ≤ cost f D k z) →
      (C:ℝ) < cost f D k x → k ≤ ((C:ℝ)+1) * (cost f D k x + 1)^C)
    {T : ℝ} (hT : (C:ℝ) + 1 ≤ T) {k₀ : ℝ} (hk₀ : ((C:ℝ)+1) * (T+1)^C < k₀)
    {x₀ : I → ℝ} (hx₀ : cost f D k₀ x₀ < T) :
    ∃ x : I → ℝ, pen D x ≤ T ∧ f x = 0 := by
  have ht : 1 ≤ T := (le_add_of_nonneg_left (Nat.cast_nonneg C)).trans hT
  have hk₀' : 0 < k₀ := lt_of_le_of_lt (by positivity) hk₀
  let S := {x : I → ℝ | pen D x ≤ T}
  have hxS : x₀ ∈ S := (pen_le_cost f D hk₀'.le x₀).trans hx₀.le
  by_contra hno
  have hpos (x : I → ℝ) (hx : x ∈ S) : 0 < (f x)^2 :=
    sq_pos_of_ne_zero (fun hz => hno ⟨x,hx,hz⟩)
  let r := fun x => (T - pen D x) / (f x)^2
  have hr : ContinuousOn r S :=
    (continuous_const.sub continuous_pen).continuousOn.div (hf.pow 2).continuousOn
      (fun x hx => (hpos x hx).ne')
  obtain ⟨y,hy,hmax⟩ := (compact hd he ht).exists_isMaxOn ⟨x₀,hxS⟩ hr
  have hk : k₀ < r y := by
    refine lt_of_lt_of_le ?_ (hmax hxS)
    exact (lt_div_iff₀ (hpos x₀ hxS)).mpr (lt_sub_iff_add_lt.mpr hx₀)
  have hky := hk₀'.trans hk
  have hyT : cost f D (r y) y = T := by
    unfold cost r
    rw [div_mul_cancel₀ _ (hpos y hy).ne',sub_add_cancel]
  have hmin (z : I → ℝ) : cost f D (r y) y ≤ cost f D (r y) z := by
    rw [hyT]
    by_cases hz : z ∈ S
    · exact sub_le_iff_le_add.mp ((div_le_iff₀ (hpos z hz)).mp (hmax hz))
    exact (le_of_not_ge hz).trans (pen_le_cost f D hky.le z)
  have hc := hcrit (r y) y hky hmin (by rw [hyT]; linarith)
  rw [hyT] at hc
  exact (hk₀.trans hk).not_ge hc

theorem small_residual {k u : ℝ} (hk : 0 ≤ k) (hu : |u| < 1/(k+1)) :
    k * u^2 < 1 := by
  have ha := abs_nonneg u
  have h := (lt_div_iff₀ (by linarith : 0 < k+1)).mp hu
  have hn := mul_nonneg hk ha
  have hu1 : |u| ≤ 1 := by nlinarith
  have hku : k * |u| < 1 := by nlinarith
  rw [← sq_abs,sq,← mul_assoc]
  exact (mul_le_of_le_one_right hn hu1).trans_lt hku

end Gap
open Gap

/-- An explicit box containing a zero whenever any exists, and a positive
lower bound on the residual throughout that box in the absence of zeros.
No positive lower bound on the dimension or on C is needed. -/
theorem cost_gap (f : (I → ℝ) → ℝ) (hf : Continuous f)
    {D : ℕ} (hd : 0 < D) (he : Even D) (C : ℕ)
    (hcrit : ∀ (k : ℝ) (x : I → ℝ), 0 < k → (∀ z, cost f D k x ≤ cost f D k z) →
      (C:ℝ) < cost f D k x → k ≤ ((C:ℝ)+1) * (cost f D k x + 1)^C) :
    ((∃ x, f x = 0) → ∃ x, (∀ i, |x i| ≤ (C:ℝ)+1) ∧ f x = 0) ∧
    (∀ T : ℕ, C+1 ≤ T → Fintype.card I * (C+1)^D < T → ∀ x : I → ℝ,
      (∀ i, |x i| ≤ (C:ℝ)+1) →
      |f x| < 1 / ((((C+1)*(T+1)^C+1:ℕ):ℝ)+1) → ∃ z, f z = 0) := by
  constructor
  · rintro ⟨r,hr⟩
    let B := max (pen D r) ((C:ℝ) + 1)
    have hrB : pen D r ≤ B := le_max_left _ _
    have hB : (C:ℝ) + 1 ≤ B := le_max_right _ _
    have hB1 : 1 ≤ B := (le_add_of_nonneg_left (Nat.cast_nonneg C)).trans hB
    let k := ((C:ℝ)+1) * (B+1)^C + 1
    have hk : ((C:ℝ)+1) * (B+1)^C < k := lt_add_one _
    have hk' : 0 < k := lt_of_le_of_lt (by positivity) hk
    have hc : Continuous (cost f D k) :=
      (continuous_const.mul (hf.pow 2)).add continuous_pen
    obtain ⟨u,_,hu⟩ := (compact hd he hB1).exists_isMinOn ⟨r,hrB⟩ hc.continuousOn
    have huB : cost f D k u ≤ B := by
      refine (hu hrB).trans ?_
      simpa [cost,hr] using hrB
    have hmin (z : I → ℝ) : cost f D k u ≤ cost f D k z := by
      rcases le_total (pen D z) B with hz | hz
      · exact hu hz
      exact huB.trans (hz.trans (pen_le_cost f D hk'.le z))
    have hle (a : ℝ) (ha : 0 ≤ a) (hab : a ≤ B) : ((C:ℝ)+1) * (a+1)^C < k :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_left hab 1) C) (by positivity)) hk
    have huC : cost f D k u ≤ (C:ℝ) := by
      by_contra! h
      exact (hle _ ((Nat.cast_nonneg C).trans h.le) huB).not_ge (hcrit k u hk' hmin h)
    obtain ⟨x,hx,hz⟩ := sublevel hf hd he hcrit (T := (C:ℝ)+1) le_rfl
      (hle _ (by positivity) hB) (huC.trans_lt (lt_add_one _))
    exact ⟨x,coordinate_bound hd he (le_add_of_nonneg_left (Nat.cast_nonneg C)) hx,hz⟩
  · intro T hT hcard x hx hfx
    let k : ℕ := (C+1)*(T+1)^C+1
    have hk : ((C:ℝ)+1) * ((T:ℝ)+1)^C < (k:ℝ) := by
      exact_mod_cast Nat.lt_succ_self ((C+1)*(T+1)^C)
    have hpx : pen D x ≤ (Fintype.card I : ℝ) * ((C:ℝ)+1)^D := by
      calc
        pen D x ≤ ∑ _i : I, ((C:ℝ)+1)^D := by
          apply Finset.sum_le_sum
          intro i _
          rw [← he.pow_abs (x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) D
        _ = _ := by simp
    have ht : (Fintype.card I : ℝ) * ((C:ℝ)+1)^D + 1 ≤ (T:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hcard
    have hcost : cost f D k x < (T:ℝ) := by
      have hl := small_residual (Nat.cast_nonneg k) hfx
      unfold cost
      linarith
    obtain ⟨z,_,hz⟩ := sublevel hf hd he hcrit (T := T) (by exact_mod_cast hT) hk hcost
    exact ⟨z,hz⟩

end RealElimination.RealFormula
