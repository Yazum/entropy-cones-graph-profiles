import Papers.EntropyConesInGraphHomomorphismProfiles.RootGroups
import Papers.EntropyConesInGraphHomomorphismProfiles.DensityTemplateMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventCone

/-! # Matching graph root laws with the common-event entropy coordinates -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

theorem finitePushforward_comp_equiv {Ω Ξ Z : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → Ξ) (e : Ξ ≃ Z) (y : Z) :
    finitePushforward w (e ∘ X) y = finitePushforward w X (e.symm y) := by
  simp only [finitePushforward, Function.comp_apply, Equiv.apply_eq_iff_eq_symm_apply]

theorem relativeSecondMoment_equiv {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (p r : Ξ → ℝ) :
    relativeSecondMoment (fun x => p (e x)) (fun x => r (e x)) = relativeSecondMoment p r :=
  e.sum_comp (fun y => p y ^ 2 / r y)

theorem productReference_uniform {I : Type*} {α : I → Type*} [∀ i, Fintype (α i)]
    (A : Finset I) (y : ∀ i : A, α i.1) :
    productReference (fun i => uniformFiniteWeight (α i)) A y =
      uniformFiniteWeight (∀ i : A, α i.1) y := by
  change (∏ i : A, 1 / (Fintype.card (α i.1) : ℝ)) =
    1 / (Fintype.card (∀ i : A, α i.1) : ℝ)
  simp [Fintype.card_pi, Nat.cast_prod]

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

def homRootVariables (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V)
    (f : H →g G) (i : I) (j : Fin k) : W := f (r (i, j))

omit [Fintype I] in
theorem marginalWeight_homRootVariables (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : Finset I) (y : A → Fin k → W) :
    marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A y =
      TemplateGluing.rootProbability H G (rootGroupSet r A) ((rootValuesEquiv r A).symm y) := by
  change finitePushforward (uniformFiniteWeight (H →g G))
    ((rootValuesEquiv r A) ∘ TemplateGluing.rootObservation H G (rootGroupSet r A)) y = _
  exact finitePushforward_comp_equiv _ _ _ y

omit [Fintype I] in
theorem rootReference_uniform (r : (I × Fin k) ↪ V) (A : Finset I) (y : A → Fin k → W) :
    productReference (fun _ : I => uniformFiniteWeight (Fin k → W)) A y =
      uniformFiniteWeight (rootGroupSet r A → W) ((rootValuesEquiv r A).symm y) := by
  rw [productReference_uniform]
  unfold uniformFiniteWeight
  rw [Fintype.card_congr (rootValuesEquiv r A)]

omit [Fintype I] in
theorem marginalSecondMoment_homRootVariables (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : Finset I) :
    relativeSecondMoment
      (marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A)
      (productReference (fun _ : I => uniformFiniteWeight (Fin k → W)) A) =
      TemplateGluing.rootSecondMoment H G (rootGroupSet r A) := by
  have hp : marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A =
      fun y => TemplateGluing.rootProbability H G (rootGroupSet r A)
        ((rootValuesEquiv r A).symm y) :=
    funext (marginalWeight_homRootVariables H G r A)
  have hr : productReference (fun _ : I => uniformFiniteWeight (Fin k → W)) A =
      fun y => uniformFiniteWeight (rootGroupSet r A → W) ((rootValuesEquiv r A).symm y) :=
    funext (rootReference_uniform r A)
  rw [hp, hr]
  exact relativeSecondMoment_equiv (rootValuesEquiv r A).symm _ _

omit [Fintype I] in
theorem marginalFactor_homRootVariables (H : SimpleGraph V) (G : SimpleGraph W)
    [Nonempty W] (r : (I × Fin k) ↪ V) (A : NonemptySubset I) (f : H →g G) :
    marginalObservationFactor (uniformFiniteWeight (H →g G)) (homRootVariables H G r)
      (fun _ : I => uniformFiniteWeight (Fin k → W)) A f =
      TemplateGluing.rootFactor H G (rootGroupSet r A.1) f := by
  change marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A.1
      (restrictObservation (homRootVariables H G r) A.1 f) /
    (productReference (fun _ : I => uniformFiniteWeight (Fin k → W)) A.1
      (restrictObservation (homRootVariables H G r) A.1 f) *
      relativeSecondMoment
        (marginalWeight (uniformFiniteWeight (H →g G)) (homRootVariables H G r) A.1)
        (productReference (fun _ : I => uniformFiniteWeight (Fin k → W)) A.1)) = _
  rw [marginalWeight_homRootVariables H G r A.1,
    rootReference_uniform (W := W) r A.1,
    marginalSecondMoment_homRootVariables H G r A.1]
  have he : (rootValuesEquiv r A.1).symm (restrictObservation (homRootVariables H G r) A.1 f) =
      TemplateGluing.rootObservation H G (rootGroupSet r A.1) f := by
    change (rootValuesEquiv r A.1).symm
      ((rootValuesEquiv r A.1) (TemplateGluing.rootObservation H G (rootGroupSet r A.1) f)) = _
    exact Equiv.symm_apply_apply _ _
  rw [he]
  unfold TemplateGluing.rootFactor
  congr 1
  rw [TemplateGluing.rootSecondMoment, relativeSecondMoment_uniform]
  change (1 / (Fintype.card (rootGroupSet r A.1 → W) : ℝ)) *
    ((Fintype.card (rootGroupSet r A.1 → W) : ℝ) * TemplateGluing.rootCollision H G _) = _
  rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end

#print axioms marginalSecondMoment_homRootVariables
#print axioms marginalFactor_homRootVariables

end EntropyConesInGraphHomomorphismProfiles

