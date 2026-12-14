import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Finite homogeneous elimination

Fourier--Motzkin elimination is proved here rather than assumed as an external
polyhedral-duality theorem. Coefficients and eliminated variables are real.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

theorem finite_bounds_between (L U : Finset ℝ)
    (hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  by_cases hL : L.Nonempty
  · refine ⟨L.max' hL, (fun l hl => L.le_max' l hl), fun u hu => ?_⟩
    exact hLU _ (L.max'_mem hL) u hu
  · by_cases hU : U.Nonempty
    · refine ⟨U.min' hU, ?_, fun u hu => U.min'_le u hu⟩
      intro l hl
      exact (hL ⟨l, hl⟩).elim
    · exact ⟨0, (fun l hl => (hL ⟨l, hl⟩).elim), fun u hu => (hU ⟨u, hu⟩).elim⟩

theorem exists_scalar_inequalities {J : Type*} [Fintype J] (a b : J → ℝ) :
    (∃ t : ℝ, ∀ j, 0 ≤ a j + b j * t) ↔
      (∀ j, b j = 0 → 0 ≤ a j) ∧
      ∀ i j, 0 < b i → b j < 0 → 0 ≤ b i * a j - b j * a i := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      simpa only [hj, zero_mul, add_zero] using ht j
    · intro i j hi hj
      have h1 := mul_nonneg hi.le (ht j)
      have h2 := mul_nonneg (neg_nonneg.mpr hj.le) (ht i)
      nlinarith
  · rintro ⟨hz, hp⟩
    let L := (Finset.univ.filter fun i => 0 < b i).image fun i => -a i / b i
    let U := (Finset.univ.filter fun i => b i < 0).image fun i => -a i / b i
    have hlu : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      intro l hl u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      have hi' : 0 < b i := (Finset.mem_filter.mp hi).2
      have hj' : b j < 0 := (Finset.mem_filter.mp hj).2
      have hh := hp i j hi' hj'
      apply (div_le_iff₀ hi').mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff_of_neg hj').mpr
      nlinarith
    obtain ⟨t, htL, htU⟩ := finite_bounds_between L U hlu
    refine ⟨t, fun j => ?_⟩
    rcases lt_trichotomy (b j) 0 with hj | hj | hj
    · have ht := htU (-a j / b j)
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      have hh := (le_div_iff_of_neg hj).mp ht
      nlinarith
    · simpa only [hj, zero_mul, add_zero] using hz j hj
    · have ht := htL (-a j / b j)
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      have hh := (div_le_iff₀ hj).mp ht
      nlinarith

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolyhedralCone.exists_real {C : Set (E × ℝ)} (hC : IsPolyhedralCone C) :
    IsPolyhedralCone {x : E | ∃ t : ℝ, (x, t) ∈ C} := by
  classical
  obtain ⟨J, _, ell, rfl⟩ := hC
  let a : J → E →L[ℝ] ℝ := fun j => (ell j).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let b : J → ℝ := fun j => ell j (0, 1)
  let eta : J ⊕ (J × J) → E →L[ℝ] ℝ
    | .inl j => if b j = 0 then a j else 0
    | .inr (i, j) => if 0 < b i ∧ b j < 0 then b i • a j - b j • a i else 0
  refine ⟨J ⊕ (J × J), inferInstance, eta, ?_⟩
  have hell (j : J) (x : E) (t : ℝ) : ell j (x, t) = a j x + b j * t := by
    have he : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by simp
    rw [he, map_add, map_smul]
    change a j x + t * b j = _
    ring
  ext x
  simp only [Set.mem_setOf_eq, hell, exists_scalar_inequalities]
  constructor
  · rintro ⟨hz, hp⟩ s
    cases s with
    | inl j =>
      change 0 ≤ (if b j = 0 then a j else 0) x
      split_ifs with hj
      · exact hz j hj
      · exact le_rfl
    | inr ij =>
      obtain ⟨i, j⟩ := ij
      change 0 ≤ (if 0 < b i ∧ b j < 0 then b i • a j - b j • a i else 0) x
      split_ifs with hij
      · exact hp i j hij.1 hij.2
      · exact le_rfl
  · intro h
    constructor
    · intro j hj
      have hh := h (Sum.inl j)
      simpa only [eta, hj, if_pos] using hh
    · intro i j hi hj
      have hh := h (Sum.inr (i, j))
      simpa only [eta, if_pos (show 0 < b i ∧ b j < 0 from ⟨hi, hj⟩), ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] using hh

end

#print axioms exists_scalar_inequalities
#print axioms IsPolyhedralCone.exists_real

end EntropyConesInGraphHomomorphismProfiles

