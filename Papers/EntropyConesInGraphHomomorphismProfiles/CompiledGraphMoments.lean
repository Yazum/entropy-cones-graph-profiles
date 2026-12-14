import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledComparisonGraphs
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredComparison
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteAnchorTests
import Papers.EntropyConesInGraphHomomorphismProfiles.RationalComparisonBridge

/-! # Actual anchor-block moments and their logarithmic coordinates -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section
set_option maxHeartbeats 1000000
open AnchoredTemplateGluing
local instance (priority := high) (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {p : ℕ} {V W : Type} [Fintype V] [Fintype W]

/-- Reindex the selected distinct root vertices by their original coordinate indices. -/
def singleRootEquiv (r : Fin p ↪ V) (S : Finset (Fin p)) : S ≃ singleRootSet r S :=
  Equiv.ofBijective (fun i => ⟨r i.val, i.val, i.property, rfl⟩)
    ⟨fun i j h => Subtype.ext (r.injective (congrArg Subtype.val h)), by
      rintro ⟨v, i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩⟩

def singleRootValuesEquiv (r : Fin p ↪ V) (S : Finset (Fin p)) :
    (singleRootSet r S → W) ≃ (S → W) :=
  Equiv.arrowCongr (singleRootEquiv r S).symm (Equiv.refl W)

omit [Fintype V] in
theorem singleRootSet_card (r : Fin p ↪ V) (S : Finset (Fin p)) :
    Nat.card (singleRootSet r S) = S.card := by
  rw [← Nat.card_congr (singleRootEquiv r S), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem marginalWeight_anchorCoordinateVariables (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W) (S : Finset (Fin p))
    (z : S → W) :
    marginalWeight (uniformFiniteWeight (AnchorHom H A G y))
      (anchorCoordinateVariables H A r G y) S z =
    anchorRootProbability H A G y (singleRootSet r S)
      ((singleRootValuesEquiv r S).symm z) := by
  change finitePushforward (uniformFiniteWeight (AnchorHom H A G y))
    ((singleRootValuesEquiv r S) ∘ anchorRootObservation H A G y (singleRootSet r S)) z = _
  exact finitePushforward_comp_equiv _ _ _ z

def anchorSecondMoment (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (S : NonemptySubset (Fin p)) : ℝ :=
  observationSecondMoment (uniformFiniteWeight (AnchorHom H A G y))
    (marginalObservations (anchorCoordinateVariables H A r G y))
    (marginalReferences (fun _ => uniformFiniteWeight W)) S

theorem anchorSecondMoment_pos [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (S : NonemptySubset (Fin p)) :
    0 < anchorSecondMoment H A r G y S := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  exact observationSecondMoment_pos (fun f => (uniformFiniteWeight_pos f).le)
    uniformFiniteWeight_sum (marginalObservations (anchorCoordinateVariables H A r G y))
    (marginalReferences (fun _ => uniformFiniteWeight W)) (fun B z => productReference_pos
      (fun _ w => uniformFiniteWeight_pos w) B.val z) S

theorem anchorKernelFactor_mean [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (S : NonemptySubset (Fin p)) :
    finiteExpectation (uniformFiniteWeight (AnchorHom H A G y))
      (anchorKernelFactors H A r G y S) = 1 := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  exact observationFactor_expectation (fun f => (uniformFiniteWeight_pos f).le)
    uniformFiniteWeight_sum (marginalObservations (anchorCoordinateVariables H A r G y))
    (marginalReferences (fun _ => uniformFiniteWeight W)) (fun B z => productReference_pos
      (fun _ w => uniformFiniteWeight_pos w) B.val z) S

theorem anchorKernelFactor_pos [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (S : NonemptySubset (Fin p))
    (f : AnchorHom H A G y) : 0 < anchorKernelFactors H A r G y S f := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  exact observationFactor_pos_on_support (fun f => (uniformFiniteWeight_pos f).le)
    uniformFiniteWeight_sum (marginalObservations (anchorCoordinateVariables H A r G y))
    (marginalReferences (fun _ => uniformFiniteWeight W)) (fun B z => productReference_pos
      (fun _ w => uniformFiniteWeight_pos w) B.val z) S f (uniformFiniteWeight_pos f).ne'

theorem anchorRawFactor_eq [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (S : NonemptySubset (Fin p))
    (f : AnchorHom H A G y) :
    anchorMarginalDensity H A G y (singleRootSet r S.val)
      (anchorRootObservation H A G y (singleRootSet r S.val) f) =
      anchorSecondMoment H A r G y S * anchorKernelFactors H A r G y S f := by
  have he : (singleRootValuesEquiv r S.val).symm
      (restrictObservation (anchorCoordinateVariables H A r G y) S.val f) =
      anchorRootObservation H A G y (singleRootSet r S.val) f :=
    by
      change (singleRootValuesEquiv r S.val).symm
        ((singleRootValuesEquiv r S.val)
          (anchorRootObservation H A G y (singleRootSet r S.val) f)) = _
      exact (singleRootValuesEquiv r S.val).symm_apply_apply _
  have hQ := (anchorSecondMoment_pos H A r G y hM S).ne'
  unfold anchorKernelFactors marginalObservationFactor observationFactor
  change _ = anchorSecondMoment H A r G y S *
    (marginalWeight (uniformFiniteWeight (AnchorHom H A G y))
      (anchorCoordinateVariables H A r G y) S.val
      (restrictObservation (anchorCoordinateVariables H A r G y) S.val f) /
      (productReference (fun _ : Fin p => uniformFiniteWeight W) S.val
      (restrictObservation (anchorCoordinateVariables H A r G y) S.val f) *
        anchorSecondMoment H A r G y S))
  rw [marginalWeight_anchorCoordinateVariables, he, productReference_uniform]
  rw [anchorMarginalDensity, singleRootSet_card]
  simp only [uniformFiniteWeight, Fintype.card_fun,
    Fintype.card_coe, Nat.card_eq_fintype_card, Nat.cast_pow]
  field_simp

def anchorProfileMoment (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (a : ProfileIndex (Fin p)) : ℝ :=
  anchorNormalizedMoment H A (profileAttachmentInterfaces r) G y a

def anchorProductMoment (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (y : A → W) (j : ℕ) : ℝ :=
  finiteExpectation (uniformFiniteWeight (AnchorHom H A G y))
    (fun f => (∏ S, anchorKernelFactors H A r G y S f) ^ j)

theorem anchorProductMoment_pos [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (j : ℕ) :
    0 < anchorProductMoment H A r G y j := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  apply finiteExpectation_pos_of_pos_on_support
    (fun f => (uniformFiniteWeight_pos f).le) uniformFiniteWeight_sum
  · intro f
    exact (pow_pos (Finset.prod_pos fun S _ => anchorKernelFactor_pos H A r G y hM S f) j).le
  · intro f _
    exact pow_pos (Finset.prod_pos fun S _ => anchorKernelFactor_pos H A r G y hM S f) j

theorem anchorProfileMoment_H (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) :
    anchorProfileMoment H A r G y (.inl ()) = 1 := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  simp [anchorProfileMoment, anchorNormalizedMoment, ProfileAttachmentIndex,
    finiteExpectation_const _ uniformFiniteWeight_sum]

theorem anchorProfileMoment_D [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (S : NonemptySubset (Fin p)) :
    anchorProfileMoment H A r G y (.inr (.inl S)) = anchorSecondMoment H A r G y S := by
  change finiteExpectation _ (fun f => ∏ _j : Unit, anchorMarginalDensity H A G y
    (singleRootSet r S.val) (anchorRootObservation H A G y (singleRootSet r S.val) f)) = _
  simp only [Fintype.prod_unique, anchorRawFactor_eq H A r G y hM S]
  rw [finiteExpectation_const_mul, anchorKernelFactor_mean H A r G y hM, mul_one]

theorem anchorProfileMoment_T [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (j : Fin 2) :
    anchorProfileMoment H A r G y (.inr (.inr j)) =
      (∏ S, anchorSecondMoment H A r G y S) ^ (j.val + 1) *
        anchorProductMoment H A r G y (j.val + 1) := by
  change finiteExpectation _ (fun f => ∏ q : NonemptySubset (Fin p) × Fin (j.val + 1),
    anchorMarginalDensity H A G y (singleRootSet r q.1.val)
      (anchorRootObservation H A G y (singleRootSet r q.1.val) f)) = _
  simp only [anchorRawFactor_eq H A r G y hM, Fintype.prod_prod_type,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow,
    Finset.prod_mul_distrib, finiteExpectation_const_mul, anchorProductMoment]

theorem anchorProfileMoment_pos [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (a : ProfileIndex (Fin p)) :
    0 < anchorProfileMoment H A r G y a := by
  rcases a with u | (S | j)
  · cases u
    rw [anchorProfileMoment_H H A r G y hM]
    norm_num
  · rw [anchorProfileMoment_D H A r G y hM]
    exact anchorSecondMoment_pos H A r G y hM S
  · rw [anchorProfileMoment_T H A r G y hM]
    exact mul_pos (pow_pos (Finset.prod_pos fun S _ =>
      anchorSecondMoment_pos H A r G y hM S) _) (anchorProductMoment_pos H A r G y hM _)

end
end EntropyConesInGraphHomomorphismProfiles




