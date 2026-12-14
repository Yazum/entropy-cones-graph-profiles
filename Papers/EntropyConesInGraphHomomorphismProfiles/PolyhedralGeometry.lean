import Papers.EntropyConesInGraphHomomorphismProfiles.ConeGeometry

/-! # Finite homogeneous halfspaces

Polyhedrality here means intersection of finitely many closed homogeneous
halfspaces, exactly the convention in the two nonpolyhedrality statements.
-/

namespace EntropyConesInGraphHomomorphismProfiles

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPolyhedralCone (C : Set E) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (ell : J → E →L[ℝ] ℝ),
    C = {x | ∀ j, 0 ≤ ell j x}

theorem IsPolyhedralCone.preimage {C : Set E} (hC : IsPolyhedralCone C)
    (f : F →L[ℝ] E) : IsPolyhedralCone (f ⁻¹' C) := by
  obtain ⟨J, _, ell, rfl⟩ := hC
  exact ⟨J, inferInstance, fun j => (ell j).comp f, rfl⟩

theorem IsPolyhedralCone.inter {C D : Set E} (hC : IsPolyhedralCone C)
    (hD : IsPolyhedralCone D) : IsPolyhedralCone (C ∩ D) := by
  obtain ⟨J, _, ell, rfl⟩ := hC
  obtain ⟨K, _, eta, rfl⟩ := hD
  refine ⟨J ⊕ K, inferInstance, Sum.elim ell eta, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem isPolyhedralCone_zero_set (ell : E →L[ℝ] ℝ) :
    IsPolyhedralCone {x | ell x = 0} := by
  refine ⟨Bool, inferInstance, (fun b => if b then ell else -ell), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
    ContinuousLinearMap.neg_apply, neg_nonneg]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem IsPolyhedralCone.isClosed {C : Set E} (hC : IsPolyhedralCone C) :
    IsClosed C := by
  obtain ⟨J, _, ell, rfl⟩ := hC
  simpa only [Set.setOf_forall] using
    (isClosed_iInter fun j => isClosed_le (continuous_const (y := (0 : ℝ))) (ell j).continuous)

theorem IsPolyhedralCone.image_equiv {C : Set E} (hC : IsPolyhedralCone C)
    (e : E ≃L[ℝ] F) : IsPolyhedralCone (e '' C) := by
  have he : e '' C = e.symm ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  rw [he]
  exact hC.preimage e.symm.toContinuousLinearMap

theorem IsExposedConeFace.isPolyhedral {C A : Set E} (hA : IsExposedConeFace C A)
    (hC : IsPolyhedralCone C) : IsPolyhedralCone A := by
  obtain ⟨ell, _, rfl⟩ := hA
  exact hC.inter (isPolyhedralCone_zero_set ell)

/-- A nonpolyhedral linear preimage of an exposed face obstructs polyhedrality
of the entire ambient cone; no image-closedness theorem is assumed. -/
theorem not_polyhedral_of_exposed_preimage {C A : Set E}
    (hA : IsExposedConeFace C A) (f : F →L[ℝ] E)
    (hbad : ¬ IsPolyhedralCone (f ⁻¹' A)) : ¬ IsPolyhedralCone C :=
  fun hC => hbad ((hA.isPolyhedral hC).preimage f)

theorem isExposedConeFace_zero_set (C : Set E) (ell : E →L[ℝ] ℝ)
    (hell : ∀ x ∈ C, 0 ≤ ell x) :
    IsExposedConeFace C {x | x ∈ C ∧ ell x = 0} :=
  ⟨ell, hell, rfl⟩

theorem IsExposedConeFace.inter {C A B : Set E}
    (hA : IsExposedConeFace C A) (hB : IsExposedConeFace C B) :
    IsExposedConeFace C (A ∩ B) := by
  obtain ⟨ell, hell, rfl⟩ := hA
  obtain ⟨eta, heta, rfl⟩ := hB
  refine ⟨ell + eta, (fun x hx => add_nonneg (hell x hx) (heta x hx)), ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hx, he⟩, ⟨_, ht⟩⟩
    exact ⟨hx, by simp [he, ht]⟩
  · rintro ⟨hx, hz⟩
    change ell x + eta x = 0 at hz
    have hzero := (add_eq_zero_iff_of_nonneg (hell x hx) (heta x hx)).mp hz
    exact ⟨⟨hx, hzero.1⟩, ⟨hx, hzero.2⟩⟩

#print axioms not_polyhedral_of_exposed_preimage
#print axioms IsExposedConeFace.inter

end EntropyConesInGraphHomomorphismProfiles
