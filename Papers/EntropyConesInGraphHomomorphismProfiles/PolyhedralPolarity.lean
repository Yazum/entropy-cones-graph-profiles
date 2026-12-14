import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralProjection
import Mathlib.Analysis.Convex.Cone.Dual

/-! # Negative polarity and finite-dimensional polyhedral duality

The bipolar statement uses Mathlib's proved separation theorem. Preservation
of finite halfspace polyhedrality is proved from local finite elimination.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def coordinateDot (a : J → ℝ) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj j

@[simp] theorem coordinateDot_apply (a x : J → ℝ) :
    coordinateDot a x = ∑ j, a j * x j := by simp [coordinateDot]

theorem coordinateDot_comm (a x : J → ℝ) : coordinateDot a x = coordinateDot x a := by
  simp only [coordinateDot_apply, mul_comm]

@[simp] theorem coordinateDot_zero : coordinateDot (0 : J → ℝ) = 0 := by
  ext x
  simp

@[simp] theorem coordinateDot_add (a b : J → ℝ) :
    coordinateDot (a + b) = coordinateDot a + coordinateDot b := by
  ext x
  simp [coordinateDot_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem coordinateDot_smul (c : ℝ) (a : J → ℝ) :
    coordinateDot (c • a) = c • coordinateDot a := by
  ext x
  simp [coordinateDot_apply, mul_assoc, Finset.mul_sum]

@[simp] theorem coordinateDot_neg (a : J → ℝ) : coordinateDot (-a) = -coordinateDot a := by
  ext x
  simp [coordinateDot_apply, Finset.sum_neg_distrib]

def functionalCoordinates (f : (J → ℝ) →L[ℝ] ℝ) : J → ℝ :=
  fun j => f (Pi.single j 1)

theorem coordinateDot_functionalCoordinates (f : (J → ℝ) →L[ℝ] ℝ) :
    coordinateDot (functionalCoordinates f) = f := by
  ext x
  rw [coordinateDot_apply]
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, smul_eq_mul, functionalCoordinates]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def negativePolar (C : Set (J → ℝ)) : ProperCone ℝ (J → ℝ) where
  carrier := {a | ∀ x ∈ C, coordinateDot a x ≤ 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    simpa only [coordinateDot_add, ContinuousLinearMap.add_apply] using add_nonpos (ha x hx) (hb x hx)
  smul_mem' := by
    intro c a ha x hx
    change coordinateDot ((c : ℝ) • a) x ≤ 0
    rw [coordinateDot_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 (ha x hx)
  isClosed' := by
    simp only [coordinateDot_comm, Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _hx =>
      isClosed_le (coordinateDot x).continuous continuous_const

@[simp] theorem mem_negativePolar (C : Set (J → ℝ)) (a : J → ℝ) :
    a ∈ negativePolar C ↔ ∀ x ∈ C, coordinateDot a x ≤ 0 := Iff.rfl

theorem negativePolar_bipolar (C : ProperCone ℝ (J → ℝ)) :
    negativePolar (negativePolar (C : Set (J → ℝ)) : Set (J → ℝ)) = C := by
  apply le_antisymm
  · intro x hx
    by_contra hnot
    obtain ⟨f, hf, hfx⟩ := C.hyperplane_separation_point hnot
    have ha : -functionalCoordinates f ∈ negativePolar (C : Set (J → ℝ)) := by
      intro z hz
      rw [coordinateDot_neg, ContinuousLinearMap.neg_apply, coordinateDot_functionalCoordinates]
      exact neg_nonpos.mpr (hf z hz)
    have hh := hx _ ha
    rw [coordinateDot_comm, coordinateDot_neg, ContinuousLinearMap.neg_apply,
      coordinateDot_functionalCoordinates] at hh
    linarith
  · intro x hx a ha
    rw [coordinateDot_comm]
    exact ha x hx

def finiteGeneratedProperCone (v : I → J → ℝ) : ProperCone ℝ (J → ℝ) where
  carrier := {y | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ finiteConeCombination v a = y}
  zero_mem' := ⟨0, fun _ => le_rfl, map_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun i => add_nonneg (ha i) (hb i), map_add _ _ _⟩
  smul_mem' := by
    rintro c x ⟨a, ha, rfl⟩
    exact ⟨(c : ℝ) • a, fun i => mul_nonneg c.2 (ha i), map_smul _ _ _⟩
  isClosed' := by
    have hh := isPolyhedralCone_nonnegative.linear_image_pi (finiteConeCombination v)
    exact hh.isClosed

theorem finiteGeneratedProperCone_isPolyhedral (v : I → J → ℝ) :
    IsPolyhedralCone (finiteGeneratedProperCone v : Set (J → ℝ)) :=
  isPolyhedralCone_nonnegative.linear_image_pi (finiteConeCombination v)

theorem mem_finiteGeneratedProperCone_self (v : I → J → ℝ) (i : I) :
    v i ∈ finiteGeneratedProperCone v := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp [finiteConeCombination_apply]

theorem negativePolar_finiteGenerated (v : I → J → ℝ) :
    (negativePolar (finiteGeneratedProperCone v : Set (J → ℝ)) : Set (J → ℝ)) =
      {x | ∀ i, coordinateDot x (v i) ≤ 0} := by
  ext x
  constructor
  · intro hx i
    exact hx _ (mem_finiteGeneratedProperCone_self v i)
  · intro hx y hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [finiteConeCombination_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha i) (hx i)

theorem IsPolyhedralCone.negativePolar {C : Set (J → ℝ)} (hC : IsPolyhedralCone C) :
    IsPolyhedralCone (negativePolar C : Set (J → ℝ)) := by
  obtain ⟨K, _, ell, rfl⟩ := hC
  let v : K → J → ℝ := fun i => -functionalCoordinates (ell i)
  have he : (EntropyConesInGraphHomomorphismProfiles.negativePolar (finiteGeneratedProperCone v : Set (J → ℝ)) : Set (J → ℝ)) =
      {x | ∀ i, 0 ≤ ell i x} := by
    rw [negativePolar_finiteGenerated]
    ext x
    simp only [Set.mem_setOf_eq, v, coordinateDot_comm x,
      coordinateDot_neg, ContinuousLinearMap.neg_apply, coordinateDot_functionalCoordinates, neg_nonpos]
  rw [← he, negativePolar_bipolar]
  exact finiteGeneratedProperCone_isPolyhedral v

theorem polyhedral_negativePolar_iff (C : ProperCone ℝ (J → ℝ)) :
    IsPolyhedralCone (negativePolar (C : Set (J → ℝ)) : Set (J → ℝ)) ↔
      IsPolyhedralCone (C : Set (J → ℝ)) := by
  constructor
  · intro h
    have hh := h.negativePolar
    rwa [negativePolar_bipolar] at hh
  · exact IsPolyhedralCone.negativePolar

end

#print axioms negativePolar_bipolar
#print axioms IsPolyhedralCone.negativePolar
#print axioms polyhedral_negativePolar_iff

end EntropyConesInGraphHomomorphismProfiles

