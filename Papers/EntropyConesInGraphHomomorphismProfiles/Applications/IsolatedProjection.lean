import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.IsolatedRows
import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.IsolatedMinimum
import Mathlib.Tactic.Ring

/-! # Thin coordinate projections of real algebraic sets are finite

The proof only uses real minima and a uniform stationary point estimate.
It does not assume general quantifier elimination.
-/

open RealElimination.RealFormula Filter Set Topology
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section
namespace Isolated

variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {d : ℕ}

/-- A point in any prescribed neighborhood of a projected zero can be
obtained as a critical coordinate for every sufficiently large penalty. -/
theorem near (hf : Continuous f) {D : ℕ} (hd : 0 < D) (he : Even D)
    (j : I) (P : Set ℝ) (hp : ∀ t : ℝ, t ∈ P ↔ ∃ x : I → ℝ, x j = t ∧ f x = 0)
    (hg : ∀ a b : ℝ, a < b → ∃ z : ℝ, a < z ∧ z < b ∧ z ∉ P)
    {t : ℝ} (ht : t ∈ P) {U : Set ℝ} (hu : U ∈ 𝓝 t) :
    ∀ᶠ k : ℝ in atTop, ∃ y : I → ℝ, y j ∈ U ∧ IsLocalMin (cost f D k) y := by
  obtain ⟨l,r,ht',hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a,hl,ha,hna⟩ := hg _ _ ht'.1
  obtain ⟨b,hb,hr,hnb⟩ := hg _ _ ht'.2
  obtain ⟨x,hx,hz⟩ := (hp _).mp ht
  have hm (s : ℝ) (hs : s ∉ P) (v : I → ℝ) (hv : v j = s) : f v ≠ 0 :=
    fun h => hs ((hp s).mpr ⟨v,hv,h⟩)
  have hi : x j ∈ Ioo a b := hx.symm ▸ (show t ∈ Ioo a b from ⟨ha,hb⟩)
  filter_upwards [local_minimum hf hd he j (hm a hna) (hm b hnb) hi hz] with k hk
  obtain ⟨y,hy,hy'⟩ := hk
  exact ⟨y,hlr ⟨hl.trans hy.1,hy.2.trans hr⟩,hy'⟩

/-- For a fixed finite collection of distinct coordinates, use a common
penalty and disjoint open neighborhoods to obtain distinct critical values. -/
theorem simultaneous (hf : Continuous f) {D : ℕ} (hd : 0 < D) (he : Even D)
    (j : I) (P : Set ℝ) (hp : ∀ t : ℝ, t ∈ P ↔ ∃ x : I → ℝ, x j = t ∧ f x = 0)
    (hg : ∀ a b : ℝ, a < b → ∃ z : ℝ, a < z ∧ z < b ∧ z ∉ P)
    (T : Finset ℝ) (ht : ↑T ⊆ P) :
    ∃ (k : ℝ) (x : T → I → ℝ), Function.Injective (fun t => x t j) ∧
      ∀ t, IsLocalMin (cost f D k) (x t) := by
  let U (t : T) := {z : ℝ | ∀ u : T, t ≠ u → |z - t.val| < |z - u.val|}
  have hu (t : T) : U t ∈ 𝓝 t.val := by
    change ∀ᶠ z in 𝓝 t.val, ∀ u : T, t ≠ u → |z - t.val| < |z - u.val|
    apply eventually_all.mpr
    intro u
    by_cases h : t = u
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hn : t.val ≠ u.val := fun heq => h (Subtype.ext heq)
    have hv : |t.val - t.val| < |t.val - u.val| := by
      rw [sub_self,abs_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr hn)
    have hm : ∀ᶠ z in 𝓝 t.val, |z - t.val| < |z - u.val| :=
      (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
        (continuous_id.sub continuous_const).abs.continuousAt hv
    exact hm.mono fun _ hz _ => hz
  have h : ∀ᶠ k : ℝ in atTop, ∀ t : T, ∃ y : I → ℝ,
      y j ∈ U t ∧ IsLocalMin (cost f D k) y :=
    eventually_all.mpr fun t => near hf hd he j P hp hg (ht t.property) (hu t)
  obtain ⟨k,hk⟩ := h.exists
  choose x hx hx' using hk
  refine ⟨k,x,?_,hx'⟩
  intro t u heq
  by_contra hn
  have hl := hx t u hn
  have hr := hx u t (Ne.symm hn)
  change x t j = x u j at heq
  rw [heq] at hl
  exact hl.not_ge hr.le

theorem bound [DecidableEq I] (hf : Expansion I d f) (j : I) {J : Type} [Fintype J]
    {k : ℝ} (x : J → I → ℝ) (hx : Function.Injective fun t => x t j)
    (hm : ∀ t, IsLocalMin (cost f (2*d+2) k) (x t)) :
    Fintype.card J ≤ Fintype.card (Index I (cutoff I (2*d))) := by
  choose q hq hq' using hf.gradient
  let D := 2*d+2
  let g (i : I) (z : I → ℝ) := (-2*k/(D:ℝ)) * (f z * q i z)
  have hd : 0 < D := by unfold D; omega
  have hD : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hg (i : I) : Expansion I (2*d) (g i) := by
    rw [two_mul]
    exact Expansion.scale _ (hf.mul (hq i))
  refine cardinal hg j x ?_ hx
  intro t i
  have h := stationary hd (hm t) i (hq' i (x t))
  rw [show D-1 = 2*d+1 by unfold D; omega] at h
  apply mul_left_cancel₀ hD
  rw [eq_neg_of_add_eq_zero_left h]
  unfold g
  rw [← mul_assoc (D:ℝ),mul_div_cancel₀ _ hD]
  ring

end Isolated

/-- A coordinate projection of a real polynomial zero set with empty
interior is finite. Coefficients may be arbitrary real numbers. -/
theorem finite_projection {I : Type} [Fintype I] (j : I) (f : MvPolynomial I ℝ)
    (P : Set ℝ)
    (hp : ∀ t : ℝ, t ∈ P ↔ ∃ x : I → ℝ, x j = t ∧ MvPolynomial.eval x f = 0)
    (hg : ∀ a b : ℝ, a < b → ∃ z : ℝ, a < z ∧ z < b ∧ z ∉ P) :
    P.Finite := by
  classical
  obtain ⟨d,hf⟩ := Isolated.Expansion.polynomial f
  let n := Fintype.card (Isolated.Index I (Isolated.cutoff I (2*d)))
  by_contra h
  obtain ⟨T,hT,hn⟩ := Set.Infinite.exists_subset_card_eq h (n+1)
  have he : Even (2*d+2) := ⟨d+1,by omega⟩
  obtain ⟨k,x,hx,hm⟩ := Isolated.simultaneous hf.continuous (by omega : 0 < 2*d+2)
    he j P hp hg T hT
  have hc : Fintype.card ↥T ≤ n := Isolated.bound hf j x hx hm
  rw [Fintype.card_coe,hn] at hc
  exact (Nat.not_succ_le_self n) hc

end
end EntropyConesInGraphHomomorphismProfiles.Applications
