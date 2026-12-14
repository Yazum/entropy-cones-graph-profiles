import Papers.EntropyConesInGraphHomomorphismProfiles.DensityTemplateMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteProducts

/-! # Root laws and moments under an actual source graph isomorphism -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TemplateGluing

noncomputable section

variable {V V' W : Type*}

def rootSetSourceIsoEquiv (e : V ≃ V') (R : Set V') : ↥(e ⁻¹' R) ≃ R :=
  Equiv.subtypeEquiv e (fun _ => Iff.rfl)

def rootValuesSourceIsoEquiv (e : V ≃ V') (R : Set V') :
    (↥(e ⁻¹' R) → W) ≃ (R → W) :=
  Equiv.arrowCongr (rootSetSourceIsoEquiv e R) (Equiv.refl W)

theorem rootObservation_sourceIso (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') (f : F →g G) :
    rootObservation F' G R (homSourceIsoEquiv F F' G e f) =
      rootValuesSourceIsoEquiv e.toEquiv R (rootObservation F G (e ⁻¹' R) f) := rfl

def rootFiberSourceIsoEquiv (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') (x : ↥(e ⁻¹' R) → W) :
    {f : F →g G // rootObservation F G (e ⁻¹' R) f = x} ≃
      {f : F' →g G // rootObservation F' G R f = rootValuesSourceIsoEquiv e.toEquiv R x} :=
  Equiv.subtypeEquiv (homSourceIsoEquiv F F' G e) (fun f => by
    rw [rootObservation_sourceIso]
    exact (rootValuesSourceIsoEquiv e.toEquiv R).injective.eq_iff.symm)

variable [Fintype V] [Fintype V'] [Fintype W]

theorem rootProbability_sourceIso (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') (x : ↥(e ⁻¹' R) → W) :
    rootProbability F G (e ⁻¹' R) x =
      rootProbability F' G R (rootValuesSourceIsoEquiv e.toEquiv R x) := by
  simp only [rootProbability, finitePushforward_uniform, finiteFiberCount,
    Fintype.card_eq_nat_card]
  rw [Nat.card_congr (rootFiberSourceIsoEquiv F F' G e R x),
    Nat.card_congr (homSourceIsoEquiv F F' G e)]

theorem rootCollision_sourceIso (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') :
    rootCollision F G (e ⁻¹' R) = rootCollision F' G R := by
  unfold rootCollision
  simp_rw [rootProbability_sourceIso F F' G e R]
  exact (rootValuesSourceIsoEquiv e.toEquiv R).sum_comp (fun x => rootProbability F' G R x ^ 2)

theorem rootSecondMoment_sourceIso [Nonempty W] (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') :
    rootSecondMoment F G (e ⁻¹' R) = rootSecondMoment F' G R := by
  have hc : Fintype.card ↥(e ⁻¹' R) = Fintype.card R := by
    simpa only [Fintype.card_eq_nat_card] using Nat.card_congr (rootSetSourceIsoEquiv e.toEquiv R)
  rw [rootSecondMoment_eq, rootSecondMoment_eq, rootCollision_sourceIso F F' G e R, hc]

theorem rootFactor_sourceIso (F : SimpleGraph V) (F' : SimpleGraph V')
    (G : SimpleGraph W) (e : F ≃g F') (R : Set V') (f : F →g G) :
    rootFactor F G (e ⁻¹' R) f =
      rootFactor F' G R (homSourceIsoEquiv F F' G e f) := by
  unfold rootFactor
  rw [rootCollision_sourceIso F F' G e R, rootProbability_sourceIso F F' G e R,
    rootObservation_sourceIso F F' G e R f]

theorem rootCommonMoment_sourceIso {D : Type*} [Fintype D]
    (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') (R : D → Set V') (j : ℕ) :
    rootCommonMoment F G (fun i => e ⁻¹' R i) j = rootCommonMoment F' G R j := by
  unfold rootCommonMoment finiteExpectation
  calc
    _ = ∑ f : F →g G, uniformFiniteWeight (F' →g G) (homSourceIsoEquiv F F' G e f) *
        (∏ i, rootFactor F' G (R i) (homSourceIsoEquiv F F' G e f)) ^ j := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [rootFactor_sourceIso F F' G e, uniformFiniteWeight,
        Fintype.card_congr (homSourceIsoEquiv F F' G e)]
    _ = _ := (homSourceIsoEquiv F F' G e).sum_comp
      (fun f : F' →g G => uniformFiniteWeight (F' →g G) f * (∏ i, rootFactor F' G (R i) f) ^ j)

#print axioms rootSecondMoment_sourceIso
#print axioms rootCommonMoment_sourceIso

end
end TemplateGluing
end EntropyConesInGraphHomomorphismProfiles


