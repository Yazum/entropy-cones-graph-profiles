import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaces
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteKernelTests

/-! # Information validity and unconditional finite-host penalties

This is equation (unconditional), with the reverse direction restricted to
actual ordinary hosts and proved by the zero-section realizations.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def densityComparisonFunctional (g : NonemptySubset I → ℝ) :
    (ProfileIndex I → ℝ) →ₗ[ℝ] ℝ :=
  positiveCoefficientMass g • densityProfileU + negativeCoefficientMass g • densityProfileV -
    (coordinateDot g).toLinearMap.comp profileQ

@[simp] theorem densityComparisonFunctional_apply (g : NonemptySubset I → ℝ)
    (y : ProfileIndex I → ℝ) :
    densityComparisonFunctional g y =
      positiveCoefficientMass g * densityProfileU y + negativeCoefficientMass g * densityProfileV y -
        coordinateDot g (profileQ y) := rfl

def ValidRelativeInequality (g : NonemptySubset I → ℝ) : Prop :=
  ∀ x ∈ nonemptyRelativeEntropyCone, coordinateDot g x ≤ 0

def FiniteHostPenaltyValidity (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (g : NonemptySubset I → ℝ) : Prop :=
  ∀ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
    0 < homCount H G → 0 ≤ densityComparisonFunctional g (densityLogVector (profileGraph H r) G)

theorem validRelativeInequality_host_bound (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V) (hI : 0 < Fintype.card I)
    (g : NonemptySubset I → ℝ) (hg : ValidRelativeInequality g) :
    FiniteHostPenaltyValidity H r g := by
  intro W _ _ G hM
  obtain ⟨d, hd, hb⟩ := densityProfile_common_bounds hMC H r G hM hI
  have hdx : restrictNonemptyLinear d ∈ nonemptyRelativeEntropyCone := by
    change extendNonemptyLinear (restrictNonemptyLinear d) ∈ relativeEntropyCone
    rwa [extend_restrict_normalized d (relativeEntropyCone_normalized hd)]
  have hv := hg _ hdx
  have hlin := linear_sandwich_bound g (profileQ (densityLogVector (profileGraph H r) G))
    (restrictNonemptyLinear d) (densityProfileU (densityLogVector (profileGraph H r) G))
    (densityProfileV (densityLogVector (profileGraph H r) G)) hb
  rw [densityComparisonFunctional_apply]
  linarith

theorem densityComparisonFunctional_zeroInverse (g x : NonemptySubset I → ℝ) :
    densityComparisonFunctional g (densityZeroInverse x) = -coordinateDot g x := by
  rw [densityComparisonFunctional_apply]
  have hz := (densityProfile_flat_iff (densityZeroInverse x)).mpr (by simp)
  rw [hz.1, hz.2, profileQ_densityZeroInverse]
  ring

theorem unconditional_relativeInequality_iff (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (z : V) (hz : z ∉ Set.range r) (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩)))
    (g : NonemptySubset I → ℝ) :
    ValidRelativeInequality g ↔ FiniteHostPenaltyValidity H r g := by
  constructor
  · exact validRelativeInequality_host_bound hMC H r hI g
  · intro hh x hx
    have hface : densityZeroInverse x ∈ densityZeroSection H r := by
      rw [densityZeroSection_eq_image hMC H hH r hk hI z hz hstar]
      exact ⟨x, hx, rfl⟩
    have hnonneg : 0 ≤ densityComparisonFunctional g (densityZeroInverse x) := by
      apply closedConicHull_nonneg (densityLogGenerators (profileGraph H r))
        (densityComparisonFunctional g).toContinuousLinearMap ?_ _ hface.1.1
      rintro _ ⟨W, hW, hne, G, hG, rfl⟩
      exact hh W hW hne G ((profileGraph_positive_iff H r G).mp hG)
    rw [densityComparisonFunctional_zeroInverse] at hnonneg
    exact neg_nonneg.mp hnonneg

end

#print axioms validRelativeInequality_host_bound
#print axioms unconditional_relativeInequality_iff

end EntropyConesInGraphHomomorphismProfiles

