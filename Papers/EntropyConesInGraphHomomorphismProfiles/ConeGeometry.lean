import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Closed conic hulls and exposed faces

The hull includes zero and all finite nonnegative linear combinations before
closure. Exposing functionals are continuous real linear maps; finite-dimensional
coordinate spaces used in the paper automatically have this continuity.
-/

open Set

namespace EntropyConesInGraphHomomorphismProfiles

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def closedConicHull (S : Set E) : ProperCone ℝ E :=
  Submodule.closure (PointedCone.hull ℝ S)

@[simp] theorem closedConicHull_coe (S : Set E) :
    (closedConicHull S : Set E) = closure (PointedCone.hull ℝ S : Set E) := rfl

theorem subset_closedConicHull (S : Set E) : S ⊆ closedConicHull S :=
  (PointedCone.subset_hull).trans subset_closure

theorem closedConicHull_le_iff (S : Set E) (C : ProperCone ℝ E) :
    closedConicHull S ≤ C ↔ S ⊆ C := by
  change Submodule.closure (PointedCone.hull ℝ S) ≤ C ↔ _
  rw [Submodule.closure_le]
  exact Submodule.span_le

theorem closedConicHull_nonneg (S : Set E) (ell : E →L[ℝ] ℝ)
    (hell : ∀ x ∈ S, 0 ≤ ell x) :
    ∀ x ∈ closedConicHull S, 0 ≤ ell x := by
  have hle : closedConicHull S ≤ (ProperCone.positive ℝ ℝ).comap ell :=
    (closedConicHull_le_iff _ _).mpr hell
  exact fun x hx => hle hx

theorem closedConicHull_minimal (S : Set E) (C : ProperCone ℝ E)
    (hS : S ⊆ C) : closedConicHull S ≤ C :=
  (closedConicHull_le_iff S C).mpr hS

/-- The manuscript's exposed-face convention includes the whole cone. -/
def IsExposedConeFace (C A : Set E) : Prop :=
  ∃ ell : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ ell x) ∧ A = {x | x ∈ C ∧ ell x = 0}

theorem isExposedConeFace_self (C : Set E) : IsExposedConeFace C C := by
  refine ⟨0, ?_, ?_⟩
  · intro x _
    exact le_rfl
  · ext x
    simp

theorem IsExposedConeFace.subset {C A : Set E} (hA : IsExposedConeFace C A) : A ⊆ C := by
  obtain ⟨ell, _, rfl⟩ := hA
  exact fun _ hx => hx.1

theorem IsExposedConeFace.isClosed {C A : Set E} (hA : IsExposedConeFace C A)
    (hC : IsClosed C) : IsClosed A := by
  obtain ⟨ell, _, rfl⟩ := hA
  exact hC.inter (isClosed_eq ell.continuous continuous_const)

theorem IsExposedConeFace.image {C A : Set E} (hA : IsExposedConeFace C A)
    (e : E ≃L[ℝ] F) : IsExposedConeFace (e '' C) (e '' A) := by
  obtain ⟨ell, hell, rfl⟩ := hA
  refine ⟨ell.comp e.symm.toContinuousLinearMap, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hell x hx
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simpa using hz⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, by simpa using hz⟩, rfl⟩

#print axioms closedConicHull_nonneg
#print axioms IsExposedConeFace.image

end EntropyConesInGraphHomomorphismProfiles
