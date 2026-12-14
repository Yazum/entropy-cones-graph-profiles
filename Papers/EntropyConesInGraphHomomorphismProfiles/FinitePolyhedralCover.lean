import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralPolarity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.NhdsWithin

/-! # Finite polyhedral covers and full-dimensional orthant pieces -/

open scoped BigOperators Classical Topology
open Set

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolyhedralCone.iInter {S : Type} [Fintype S] (C : S → Set E)
    (hC : ∀ s, IsPolyhedralCone (C s)) : IsPolyhedralCone (⋂ s, C s) := by
  classical
  choose J hJ ell heq using hC
  letI (s : S) : Fintype (J s) := hJ s
  refine ⟨(s : S) × J s, inferInstance, fun q => ell q.1 q.2, ?_⟩
  ext x
  simp only [mem_iInter, heq, mem_setOf_eq, Sigma.forall]

theorem IsPolyhedralCone.zero_mem {C : Set E} (hC : IsPolyhedralCone C) : (0 : E) ∈ C := by
  obtain ⟨J, _, ell, rfl⟩ := hC
  simp

variable {I J : Type} [Fintype I] [Fintype J]

def blockProjection (i : I) : (I × J → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i, j)

def blockSum : (I × J → ℝ) →L[ℝ] (J → ℝ) := ∑ i, blockProjection i

omit [Fintype I] [Fintype J] in
@[simp] theorem blockProjection_apply (i : I) (x : I × J → ℝ) (j : J) :
    blockProjection i x j = x (i, j) := rfl

omit [Fintype J] in
@[simp] theorem blockSum_apply (x : I × J → ℝ) (j : J) :
    blockSum x j = ∑ i, x (i, j) := by simp [blockSum]

theorem polyhedral_of_finite_cover (C : ProperCone ℝ (J → ℝ)) (K : I → Set (J → ℝ))
    (hK : ∀ i, IsPolyhedralCone (K i)) (hsub : ∀ i, K i ⊆ C)
    (hcover : ∀ x ∈ C, ∃ i, x ∈ K i) : IsPolyhedralCone (C : Set (J → ℝ)) := by
  have hp := IsPolyhedralCone.iInter (fun i => blockProjection i ⁻¹' K i)
    (fun i => (hK i).preimage (blockProjection i))
  have himg := hp.linear_image_pi (blockSum (I := I) (J := J))
  convert himg using 1
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hcover x hx
    let a : I × J → ℝ := fun q => if q.1 = i then x q.2 else 0
    refine ⟨a, ?_, ?_⟩
    · simp only [mem_iInter, mem_preimage]
      intro s
      by_cases hs : s = i
      · subst s
        have he : blockProjection i a = x := by ext j; simp [a]
        rwa [he]
      · have he : blockProjection s a = 0 := by ext j; simp [a, hs]
        rw [he]
        exact (hK s).zero_mem
    · ext j
      simp [a]
  · rintro ⟨a, ha, rfl⟩
    simp only [blockSum, ContinuousLinearMap.sum_apply]
    change (∑ i, blockProjection i a) ∈ C
    apply C.sum_mem
    intro i _
    exact hsub i (mem_iInter.mp ha i)

def coordinateOrthant (s : J → Bool) : ProperCone ℝ (J → ℝ) where
  carrier := {x | ∀ j, if s j then 0 ≤ x j else x j ≤ 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    have hxj := hx j
    have hyj := hy j
    cases hs : s j
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hxj hyj ⊢
      exact add_nonpos hxj hyj
    · simp only [hs, ↓reduceIte] at hxj hyj ⊢
      exact add_nonneg hxj hyj
  smul_mem' := by
    intro c x hx j
    cases hs : s j
    · have hh := hx j
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh ⊢
      exact mul_nonpos_of_nonneg_of_nonpos c.2 hh
    · have hh := hx j
      simp only [hs, ↓reduceIte] at hh ⊢
      exact mul_nonneg c.2 hh
  isClosed' := by
    simp only [setOf_forall]
    apply isClosed_iInter
    intro j
    cases hs : s j
    · simpa only [hs, Bool.false_eq_true, ↓reduceIte] using
        isClosed_le (continuous_apply j) (continuous_const (y := (0 : ℝ)))
    · simpa only [hs, ↓reduceIte] using
        isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply j)

theorem coordinateOrthant_isPolyhedral (s : J → Bool) :
    IsPolyhedralCone (coordinateOrthant s : Set (J → ℝ)) := by
  refine ⟨J, inferInstance, fun j => if s j then ContinuousLinearMap.proj j
    else -ContinuousLinearMap.proj j, ?_⟩
  ext x
  change (∀ j, if s j then 0 ≤ x j else x j ≤ 0) ↔ _
  simp only [mem_setOf_eq]
  apply forall_congr'
  intro j
  cases s j <;> simp

theorem strictSign_mem_interior_orthant (x : J → ℝ) (hx : ∀ j, x j ≠ 0) :
    ∃ s : J → Bool, x ∈ interior (coordinateOrthant s : Set (J → ℝ)) := by
  let s : J → Bool := fun j => decide (0 < x j)
  let U : Set (J → ℝ) := {y | ∀ j, if s j then 0 < y j else y j < 0}
  have hU : IsOpen U := by
    simp only [U, setOf_forall]
    apply isOpen_iInter_of_finite
    intro j
    cases hs : s j
    · simpa only [hs, Bool.false_eq_true, ↓reduceIte] using
        isOpen_lt (continuous_apply j) (continuous_const (y := (0 : ℝ)))
    · simpa only [hs, ↓reduceIte] using
        isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply j)
  have hxU : x ∈ U := by
    intro j
    by_cases hj : 0 < x j
    · simp [s, hj]
    · have hneg : x j < 0 := lt_of_le_of_ne (le_of_not_gt hj) (hx j)
      simpa [s, hj] using hneg
  have hsub : U ⊆ coordinateOrthant s := by
    intro y hy j
    have hh := hy j
    cases hs : s j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> exact hh.le
  exact ⟨s, interior_mono hsub (by rwa [hU.interior_eq])⟩

omit [Fintype J] in
theorem dense_nonzero_coordinates : Dense {x : J → ℝ | ∀ j, x j ≠ 0} := by
  have hh := dense_pi (s := fun _ : J => ({(0 : ℝ)}ᶜ)) Set.univ
    (fun _ _ => dense_compl_singleton (0 : ℝ))
  convert hh using 1
  ext x
  simp

/-- Only orthants meeting the cone in ambient interior are needed to cover it. -/
theorem fullDimensional_orthants_cover (C : ProperCone ℝ (J → ℝ))
    (hInt : (interior (C : Set (J → ℝ))).Nonempty) :
    ∀ x ∈ C, ∃ s : J → Bool,
      (interior ((C : Set (J → ℝ)) ∩ coordinateOrthant s)).Nonempty ∧
      x ∈ (C : Set (J → ℝ)) ∩ coordinateOrthant s := by
  let Good := {s : J → Bool // (interior ((C : Set (J → ℝ)) ∩ coordinateOrthant s)).Nonempty}
  let K : Set (J → ℝ) := ⋃ s : Good, (C : Set (J → ℝ)) ∩ coordinateOrthant s.1
  have hKclosed : IsClosed K :=
    isClosed_iUnion_of_finite fun s : Good => C.isClosed.inter (coordinateOrthant s.1).isClosed
  have hsub : interior (C : Set (J → ℝ)) ∩ {x : J → ℝ | ∀ j, x j ≠ 0} ⊆ K := by
    rintro x ⟨hx, hnonzero⟩
    obtain ⟨s, hs⟩ := strictSign_mem_interior_orthant x hnonzero
    have hg : (interior ((C : Set (J → ℝ)) ∩ coordinateOrthant s)).Nonempty := by
      refine ⟨x, ?_⟩
      rw [interior_inter]
      exact ⟨hx, hs⟩
    exact mem_iUnion.mpr ⟨⟨s, hg⟩, interior_subset hx, interior_subset hs⟩
  have hfirst : interior (C : Set (J → ℝ)) ⊆ K := by
    have hd := (dense_nonzero_coordinates (J := J)).open_subset_closure_inter
      (isOpen_interior (s := (C : Set (J → ℝ))))
    exact hd.trans ((closure_mono hsub).trans hKclosed.closure_subset)
  have hcover : (C : Set (J → ℝ)) ⊆ K := by
    have hc := C.convex.closure_interior_eq_closure_of_nonempty_interior hInt
    rw [C.isClosed.closure_eq] at hc
    rw [← hc]
    exact closure_minimal hfirst hKclosed
  intro x hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover hx)
  exact ⟨s.1, s.2, hs⟩

theorem exists_fullDimensional_nonpolyhedral_orthant (C : ProperCone ℝ (J → ℝ))
    (hInt : (interior (C : Set (J → ℝ))).Nonempty)
    (hNP : ¬ IsPolyhedralCone (C : Set (J → ℝ))) :
    ∃ s : J → Bool,
      (interior ((C : Set (J → ℝ)) ∩ coordinateOrthant s)).Nonempty ∧
      ¬ IsPolyhedralCone ((C : Set (J → ℝ)) ∩ coordinateOrthant s) := by
  by_contra! h
  let Good := {s : J → Bool // (interior ((C : Set (J → ℝ)) ∩ coordinateOrthant s)).Nonempty}
  apply hNP
  apply polyhedral_of_finite_cover C
    (fun s : Good => (C : Set (J → ℝ)) ∩ coordinateOrthant s.1)
    (fun s => h s.1 s.2) (fun _ => inter_subset_left)
  intro x hx
  obtain ⟨s, hs, hxs⟩ := fullDimensional_orthants_cover C hInt x hx
  exact ⟨⟨s, hs⟩, hxs⟩

theorem strictNegative_mem_interior_polar (C : Set (J → ℝ))
    (hC : ∀ x ∈ C, ∀ j, 0 ≤ x j) (a : J → ℝ) (ha : ∀ j, a j < 0) :
    a ∈ interior (negativePolar C : Set (J → ℝ)) := by
  let U : Set (J → ℝ) := {b | ∀ j, b j < 0}
  have hU : IsOpen U := by
    simp only [U, setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have hsub : U ⊆ negativePolar C := by
    intro b hb x hx
    rw [coordinateDot_apply]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hb j).le (hC x hx j)
  exact interior_mono hsub (by rwa [hU.interior_eq])

theorem negativePolar_interior_nonempty (C : Set (J → ℝ))
    (hC : ∀ x ∈ C, ∀ j, 0 ≤ x j) :
    (interior (negativePolar C : Set (J → ℝ))).Nonempty :=
  ⟨fun _ => -1, strictNegative_mem_interior_polar C hC _ (fun _ => by norm_num)⟩

end

#print axioms exists_fullDimensional_nonpolyhedral_orthant
#print axioms negativePolar_interior_nonempty
#print axioms polyhedral_of_finite_cover
#print axioms strictSign_mem_interior_orthant

end EntropyConesInGraphHomomorphismProfiles

