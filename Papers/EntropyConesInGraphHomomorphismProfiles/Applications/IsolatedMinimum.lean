import Papers.RealElimination.RealStationary

/-! # Local minima between two missing coordinate levels

At large common penalty a zero strictly between two levels forces a local
minimum of the penalized cost there. No control of solutions at infinity
is needed, since each interval is treated in a compact sublevel set.
-/

open RealElimination.RealFormula Filter Set Topology
namespace EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
noncomputable section

variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {D : ℕ}

theorem boundary (hf : Continuous f) (hd : 0 < D) (he : Even D)
    {T : ℝ} (ht : 1 ≤ T) (j : I) {b : ℝ} (hb : ∀ x : I → ℝ, x j = b → f x ≠ 0) :
    ∀ᶠ k : ℝ in atTop, ∀ x : I → ℝ, pen D x ≤ T → x j = b → T < cost f D k x := by
  let B := {x : I → ℝ | pen D x ≤ T} ∩ {x | x j = b}
  have hB : IsCompact B :=
    (Gap.compact hd he ht).inter_right (isClosed_eq (continuous_apply j) continuous_const)
  by_cases h : B.Nonempty
  · obtain ⟨w,hw,hm⟩ := hB.exists_isMinOn h (hf.pow 2).continuousOn
    have hp : 0 < (f w)^2 := sq_pos_of_ne_zero (hb w hw.2)
    filter_upwards [eventually_gt_atTop (T / (f w)^2),eventually_ge_atTop (0:ℝ)]
      with k hk hk₀
    intro x hx hb'
    have ha := (div_lt_iff₀ hp).mp hk
    have hc : (f w)^2 ≤ (f x)^2 := hm (show x ∈ B from ⟨hx,hb'⟩)
    have hz : 0 ≤ pen D x := Finset.sum_nonneg fun i _ => he.pow_nonneg (x i)
    exact (ha.trans_le (mul_le_mul_of_nonneg_left hc hk₀)).trans_le
      (le_add_of_nonneg_right hz)
  exact Eventually.of_forall fun _ x hx hb' => (h ⟨x,hx,hb'⟩).elim

theorem local_minimum (hf : Continuous f) (hd : 0 < D) (he : Even D)
    (j : I) {a b : ℝ}
    (ha : ∀ x : I → ℝ, x j = a → f x ≠ 0)
    (hb : ∀ x : I → ℝ, x j = b → f x ≠ 0)
    {x : I → ℝ} (hx : x j ∈ Ioo a b) (hz : f x = 0) :
    ∀ᶠ k : ℝ in atTop, ∃ y : I → ℝ, y j ∈ Ioo a b ∧ IsLocalMin (cost f D k) y := by
  let T := max 1 (pen D x + 1)
  have hT : 1 ≤ T := le_max_left _ _
  have hxT : pen D x < T := (lt_add_one _).trans_le (le_max_right _ _)
  let S := {y : I → ℝ | pen D y ≤ T} ∩ {y | y j ∈ Icc a b}
  have hc : IsCompact S := (Gap.compact hd he hT).inter_right
    (isClosed_Icc.preimage (continuous_apply j))
  have hS : x ∈ S := ⟨hxT.le,hx.1.le,hx.2.le⟩
  filter_upwards [boundary hf hd he hT j ha,boundary hf hd he hT j hb,
    eventually_ge_atTop (0:ℝ)] with k hka hkb hk
  have hc' : Continuous (cost f D k) :=
    (continuous_const.mul (hf.pow 2)).add Gap.continuous_pen
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn ⟨x,hS⟩ hc'.continuousOn
  have hyT : cost f D k y < T := (hm hS).trans_lt (by simpa [cost,hz] using hxT)
  have hpen := (Gap.pen_le_cost f D hk y).trans_lt hyT
  have hya : a < y j :=
    lt_of_le_of_ne hy.2.1 fun h => (hka y hy.1 h.symm).not_ge hyT.le
  have hyb : y j < b :=
    lt_of_le_of_ne hy.2.2 fun h => (hkb y hy.1 h).not_ge hyT.le
  refine ⟨y,⟨hya,hyb⟩,hm.isLocalMin ?_⟩
  have hp : ∀ᶠ z in 𝓝 y, pen D z < T := Gap.continuous_pen.continuousAt.eventually_lt
    continuousAt_const hpen
  have hi : ∀ᶠ z in 𝓝 y, z j ∈ Ioo a b :=
    (continuous_apply j).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hya hyb)
  exact (hp.and hi).mono fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem stationary [DecidableEq I] (hd : 0 < D) {k : ℝ} {x : I → ℝ}
    (hmin : IsLocalMin (cost f D k) x) (i : I) {a : ℝ}
    (ha : HasDerivAt (fun t => f (vary x i t)) a 0) :
    (D : ℝ) * (x i)^(D-1) + k * (2 * f x * a) = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hc : ContinuousAt (vary x i) 0 :=
    continuousAt_pi.mpr fun j => (vary_deriv x i j).continuousAt
  have hm : IsLocalMin (fun t => cost f (d+1) k (vary x i t)) 0 := by
    exact IsLocalMin.comp_continuous (f := cost f (d+1) k) (g := vary x i)
      (by rwa [vary_zero]) hc
  have h := hm.hasDerivAt_eq_zero
    (((ha.fun_pow 2).const_mul k).add (pen_deriv x i (d+1)))
  rw [add_comm]
  simpa using h

end
end EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
