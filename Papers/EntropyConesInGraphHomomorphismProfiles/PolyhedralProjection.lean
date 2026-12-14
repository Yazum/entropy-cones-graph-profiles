import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralElimination

/-! # Finite-dimensional projections and finite generated cones -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPolyhedralCone.exists_fin (n : ℕ) {C : Set (E × (Fin n → ℝ))}
    (hC : IsPolyhedralCone C) :
    IsPolyhedralCone {x : E | ∃ z : Fin n → ℝ, (x, z) ∈ C} := by
  induction n with
  | zero =>
    have hh := hC.preimage (ContinuousLinearMap.inl ℝ E (Fin 0 → ℝ))
    convert hh using 1
    ext x
    constructor
    · rintro ⟨z, hz⟩
      have he : z = 0 := Subsingleton.elim _ _
      simpa only [he] using hz
    · intro hx
      exact ⟨0, hx⟩
  | succ n ih =>
    let f : ((E × (Fin n → ℝ)) × ℝ) →ₗ[ℝ] (E × (Fin (n + 1) → ℝ)) :=
      { toFun := fun p => (p.1.1, Fin.cons p.2 p.1.2)
        map_add' := by
          intro p q
          apply Prod.ext
          · rfl
          · funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        map_smul' := by
          intro c p
          apply Prod.ext
          · rfl
          · funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
    have hh := ih ((hC.preimage f.toContinuousLinearMap).exists_real)
    convert hh using 1
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨Fin.tail z, z 0, ?_⟩
      change (x, Fin.cons (z 0) (Fin.tail z)) ∈ C
      rwa [Fin.cons_self_tail]
    · rintro ⟨z, t, ht⟩
      exact ⟨Fin.cons t z, ht⟩

theorem IsPolyhedralCone.exists_fun {J : Type} [Fintype J] {C : Set (E × (J → ℝ))}
    (hC : IsPolyhedralCone C) :
    IsPolyhedralCone {x : E | ∃ z : J → ℝ, (x, z) ∈ C} := by
  let e := Fintype.equivFin J
  let f : (E × (Fin (Fintype.card J) → ℝ)) →ₗ[ℝ] (E × (J → ℝ)) :=
    { toFun := fun p => (p.1, fun j => p.2 (e j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh := (hC.preimage f.toContinuousLinearMap).exists_fin (Fintype.card J)
  convert hh using 1
  ext x
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun i => z (e.symm i), ?_⟩
    change (x, fun j => z (e.symm (e j))) ∈ C
    simpa only [Equiv.symm_apply_apply] using hz
  · rintro ⟨z, hz⟩
    exact ⟨fun j => z (e j), hz⟩

omit [FiniteDimensional ℝ E] in
theorem isPolyhedralCone_kernel {J : Type} [Fintype J] (f : E →L[ℝ] (J → ℝ)) :
    IsPolyhedralCone {x | f x = 0} := by
  refine ⟨J ⊕ J, inferInstance,
    Sum.elim (fun j => (ContinuousLinearMap.proj j).comp f)
      (fun j => -(ContinuousLinearMap.proj j).comp f), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.neg_apply,
    neg_nonneg, funext_iff, Pi.zero_apply]
  constructor
  · intro h
    exact ⟨fun j => (h j).ge, fun j => (h j).le⟩
  · rintro ⟨hp, hn⟩ j
    exact le_antisymm (hn j) (hp j)

variable {I J : Type} [Fintype I] [Fintype J]

theorem IsPolyhedralCone.linear_image_pi {C : Set (I → ℝ)} (hC : IsPolyhedralCone C)
    (f : (I → ℝ) →L[ℝ] (J → ℝ)) : IsPolyhedralCone (f '' C) := by
  have hh := ((hC.preimage (ContinuousLinearMap.snd ℝ (J → ℝ) (I → ℝ))).inter
    (isPolyhedralCone_kernel
      (f.comp (ContinuousLinearMap.snd ℝ (J → ℝ) (I → ℝ)) -
        ContinuousLinearMap.fst ℝ (J → ℝ) (I → ℝ)))).exists_fun
  convert hh using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, sub_self _⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, sub_eq_zero.mp he⟩

theorem isPolyhedralCone_nonnegative :
    IsPolyhedralCone {x : I → ℝ | ∀ i, 0 ≤ x i} :=
  ⟨I, inferInstance, fun i => ContinuousLinearMap.proj i, rfl⟩

def finiteConeCombination (v : I → J → ℝ) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

omit [Fintype J] in
@[simp] theorem finiteConeCombination_apply (v : I → J → ℝ) (a : I → ℝ) :
    finiteConeCombination v a = ∑ i, a i • v i := by
  simp [finiteConeCombination]

theorem isPolyhedralCone_finite_generated (v : I → J → ℝ) :
    IsPolyhedralCone {y : J → ℝ | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ y = ∑ i, a i • v i} := by
  have hh := isPolyhedralCone_nonnegative.linear_image_pi (finiteConeCombination v)
  convert hh using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image, finiteConeCombination_apply]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

end

#print axioms IsPolyhedralCone.exists_fun
#print axioms IsPolyhedralCone.linear_image_pi
#print axioms isPolyhedralCone_finite_generated

end EntropyConesInGraphHomomorphismProfiles

