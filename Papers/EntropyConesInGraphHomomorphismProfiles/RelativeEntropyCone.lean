import Papers.EntropyConesInGraphHomomorphismProfiles.ModularEntropy
import Papers.EntropyConesInGraphHomomorphismProfiles.NormalizedEntropyCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The relative-entropy cone and the approved tight/modular input

The only external mathematical input in this file is the explicitly named
theorem parameter TightModularInput. The closure/closed-conic-hull bridge,
monotonicity, nonnegative modular inclusion, and the integer-coordinate
involution are proved in the imported local modules.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- Minimal pointwise form of the cited Matúš--Csirmaz preservation theorem. -/
def TightPartPreservesAlmostEntropic (I : Type) [Fintype I] : Prop :=
  ∀ h : Finset I → ℝ, h ∈ almostEntropicCone I → tightPartMap h ∈ almostEntropicCone I

/-- The first and only external parameter used by the cone isomorphism.
Its positive-cardinality range is exactly the range needed in the paper.
Source and object identification are recorded in ExternalInputs.md. -/
def TightModularInput : Prop :=
  ∀ p : ℕ, 0 < p → TightPartPreservesAlmostEntropic (Fin p)

variable {I : Type} [Fintype I]

/-- Equation (Dcone) of the manuscript, retaining the empty coordinate at zero. -/
def relativeEntropyCone : Set (Finset I → ℝ) :=
  {x | ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧
    ∃ h ∈ almostEntropicCone I, x = modularMap b + totalCorrelationMap h}

def entropyRelativeRealEquiv : (Finset I → ℝ) ≃ₗ[ℝ] (Finset I → ℝ) :=
  entropyRelativeEquiv

def entropyRelativeContinuous : (Finset I → ℝ) →L[ℝ] (Finset I → ℝ) :=
  entropyRelativeMap.toContinuousLinearMap

theorem mem_relativeEntropyCone_iff
    (hMC : TightPartPreservesAlmostEntropic I) (x : Finset I → ℝ) :
    x ∈ relativeEntropyCone ↔ entropyRelativeMap x ∈ almostEntropicCone I := by
  constructor
  · rintro ⟨b, hb, h, hh, rfl⟩
    rw [map_add, entropyRelative_modular, entropyRelative_totalCorrelation]
    exact almostEntropicCone_add (modular_mem_almostEntropicCone b hb) (hMC h hh)
  · intro hx
    refine ⟨lastIncrementMap (entropyRelativeMap x),
      almostEntropic_lastIncrement_nonneg hx, tightPartMap (entropyRelativeMap x),
      hMC _ hx, ?_⟩
    calc
      x = entropyRelativeMap (entropyRelativeMap x) := (entropyRelative_involutive x).symm
      _ = totalCorrelationMap (tightPartMap (entropyRelativeMap x)) +
          modularMap (lastIncrementMap (entropyRelativeMap x)) := entropyRelative_decomposition _
      _ = _ := add_comm _ _

theorem entropyRelative_image_almostEntropic
    (hMC : TightPartPreservesAlmostEntropic I) :
    entropyRelativeEquiv '' (almostEntropicCone I : Set (Finset I → ℝ)) =
      relativeEntropyCone := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    apply (mem_relativeEntropyCone_iff hMC _).mpr
    change entropyRelativeMap (entropyRelativeMap h) ∈ almostEntropicCone I
    rw [entropyRelative_involutive h]
    exact hh
  · intro hx
    exact ⟨entropyRelativeMap x, (mem_relativeEntropyCone_iff hMC x).mp hx,
      entropyRelative_involutive x⟩

theorem relativeEntropyCone_eq_preimage
    (hMC : TightPartPreservesAlmostEntropic I) :
    relativeEntropyCone = (entropyRelativeContinuous (I := I)) ⁻¹' (almostEntropicCone I : Set (Finset I → ℝ)) := by
  ext x
  exact mem_relativeEntropyCone_iff hMC x

theorem relativeEntropyCone_isClosed (hMC : TightPartPreservesAlmostEntropic I) :
    IsClosed (relativeEntropyCone (I := I)) := by
  rw [relativeEntropyCone_eq_preimage hMC]
  exact (almostEntropicCone_isClosed I).preimage entropyRelativeContinuous.continuous

theorem relativeEntropyCone_convex (hMC : TightPartPreservesAlmostEntropic I) :
    Convex ℝ (relativeEntropyCone (I := I)) := by
  rw [relativeEntropyCone_eq_preimage hMC]
  exact (almostEntropicCone_convex I).linear_preimage entropyRelativeContinuous.toLinearMap

omit [Fintype I] in
theorem zero_mem_relativeEntropyCone :
    (0 : Finset I → ℝ) ∈ relativeEntropyCone := by
  refine ⟨0, fun _ => le_rfl, 0, zero_mem_almostEntropicCone I, ?_⟩
  simp

omit [Fintype I] in
theorem modular_mem_relativeEntropyCone (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    modularMap b ∈ relativeEntropyCone := by
  exact ⟨b, hb, 0, zero_mem_almostEntropicCone I, by simp⟩

omit [Fintype I] in
theorem relativeEntropyCone_normalized {x : Finset I → ℝ}
    (hx : x ∈ relativeEntropyCone) : x ∅ = 0 := by
  obtain ⟨b, _, h, hh, rfl⟩ := hx
  simp [almostEntropic_empty hh]

/-- The cited input now applies to precisely the manuscript's cone definition. -/
theorem relativeEntropyCone_source_isomorphism
    (hMC : TightModularInput) (p : ℕ) (hp : 0 < p) :
    (entropyRelativeRealEquiv (I := Fin p)) '' (almostEntropicCone (Fin p) : Set (Finset (Fin p) → ℝ)) =
      relativeEntropyCone (I := Fin p) ∧ IsClosed (relativeEntropyCone (I := Fin p)) :=
  ⟨entropyRelative_image_almostEntropic (I := Fin p) (hMC p hp),
    relativeEntropyCone_isClosed (I := Fin p) (hMC p hp)⟩

end

#print axioms mem_relativeEntropyCone_iff
#print axioms relativeEntropyCone_source_isomorphism

end EntropyConesInGraphHomomorphismProfiles
