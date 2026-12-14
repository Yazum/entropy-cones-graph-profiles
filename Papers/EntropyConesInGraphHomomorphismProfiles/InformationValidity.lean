import Papers.EntropyConesInGraphHomomorphismProfiles.RationalComparisonBridge
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaceIsomorphisms
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure

/-! # Finite-law validity and the invertible executable coefficient transform -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {p : ℕ}

/-- The input inequality is required on every finite joint law, with no
alphabet bound and with zero probability weights allowed. -/
def InformationInequalityValid (a : NonemptySubset (Fin p) → ℚ) : Prop :=
  ∀ (Ω : Type) (_ : Fintype Ω) (β : Fin p → Type) (_ : ∀ i, Fintype (β i))
    (w : Ω → ℝ) (X : Ω → ∀ i, β i),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
    ∑ A, (a A : ℝ) * entropyVector w X A.1 ≤ 0

theorem informationInequalityValid_iff_entropic (a : NonemptySubset (Fin p) → ℚ) :
    InformationInequalityValid a ↔
      ∀ h ∈ EntropicVectors (Fin p), ∑ A, (a A : ℝ) * h A.1 ≤ 0 := by
  constructor
  · intro hv h hh
    obtain ⟨Ω, hΩ, β, hβ, w, X, hw, hs, rfl⟩ := hh
    exact hv Ω hΩ β hβ w X hw hs
  · intro hv Ω hΩ β hβ w X hw hs
    exact hv _ ⟨Ω, hΩ, β, hβ, w, X, hw, hs, rfl⟩

theorem informationInequalityValid_iff_almostEntropic (a : NonemptySubset (Fin p) → ℚ) :
    InformationInequalityValid a ↔
      ∀ h ∈ almostEntropicCone (Fin p), ∑ A, (a A : ℝ) * h A.1 ≤ 0 := by
  rw [informationInequalityValid_iff_entropic]
  constructor
  · intro hv h hh
    have hcl : IsClosed {h : Finset (Fin p) → ℝ | ∑ A, (a A : ℝ) * h A.1 ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    apply closure_minimal hv hcl
    change h ∈ (almostEntropicCone (Fin p) : Set (Finset (Fin p) → ℝ)) at hh
    rwa [almostEntropicCone_eq_closure] at hh
  · intro hv h hh
    exact hv h (entropicVectors_subset_almostEntropicCone _ hh)

theorem informationInequalityValid_iff_relative
    (hMC : TightPartPreservesAlmostEntropic (Fin p)) (a : NonemptySubset (Fin p) → ℚ) :
    InformationInequalityValid a ↔
      ValidRelativeInequality (fun A => (informationToRelativeCoefficients a A : ℝ)) := by
  rw [informationInequalityValid_iff_almostEntropic, informationToRelative_valid_iff hMC,
    validRelativeInequality_iff_full]

theorem informationToRelative_coordinateDot (a : NonemptySubset (Fin p) → ℚ)
    (x : NonemptySubset (Fin p) → ℝ) :
    coordinateDot (fun A => (informationToRelativeCoefficients a A : ℝ)) x =
      coordinateDot (fun A => (a A : ℝ)) (nonemptyEntropyRelativeRealEquiv x) := by
  rw [coordinateDot_apply, coordinateDot_apply, nonemptyEntropyRelativeRealEquiv_apply]
  simp only [restrictNonemptyLinear_apply, extendNonemptyLinear_apply]
  convert informationToRelative_pairing a x using 1
  congr 1
  funext A
  congr 1
  exact congrArg (fun d : DecidableEq (Fin p) =>
    @entropyRelativeMap (Fin p) ℝ inferInstance d inferInstance
      (extendNonemptyCoordinates x) A.1) (Subsingleton.elim _ _)

/-- Every rational relative-entropy inequality is the transform of an actual
rational information inequality. Thus finite-test counterexamples stay within
the algorithm's input class. -/
theorem informationToRelative_involutive (a : NonemptySubset (Fin p) → ℚ) :
    informationToRelativeCoefficients (informationToRelativeCoefficients a) = a := by
  funext A
  have h : (informationToRelativeCoefficients (informationToRelativeCoefficients a) A : ℝ) =
      (a A : ℝ) := by
    have hh := informationToRelative_coordinateDot (informationToRelativeCoefficients a)
      (Pi.single A (1 : ℝ))
    rw [informationToRelative_coordinateDot a, nonemptyEntropyRelative_involutive] at hh
    simpa only [coordinateDot_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hh
  exact_mod_cast h

theorem informationToRelative_surjective :
    Function.Surjective (informationToRelativeCoefficients (p := p)) :=
  fun a => ⟨informationToRelativeCoefficients a, informationToRelative_involutive a⟩

end

#print axioms informationInequalityValid_iff_almostEntropic
#print axioms informationToRelative_involutive

end EntropyConesInGraphHomomorphismProfiles




