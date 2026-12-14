import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyLinearCoordinates
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! # Normalized entropy coordinates and their rational involution

The empty-set coordinate is fixed to zero. Restriction to nonempty subsets is
a genuine linear equivalence, not an unproved dimension identification.
-/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

def normalizedEntropySpace : Submodule K (SetFunction I K) :=
  LinearMap.ker (LinearMap.proj ∅)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_normalizedEntropySpace (h : SetFunction I K) :
    h ∈ normalizedEntropySpace ↔ h ∅ = 0 := Iff.rfl

def normalizedEntropyRelativeEquiv :
    normalizedEntropySpace (I := I) (K := K) ≃ₗ[K] normalizedEntropySpace (I := I) (K := K) where
  toFun h := ⟨entropyRelativeMap h.1, by
    change entropyRelativeMap h.1 ∅ = 0
    exact entropyRelative_preserves_normalization h.1
      ((mem_normalizedEntropySpace h.1).mp h.2)⟩
  invFun h := ⟨entropyRelativeMap h.1, by
    change entropyRelativeMap h.1 ∅ = 0
    exact entropyRelative_preserves_normalization h.1
      ((mem_normalizedEntropySpace h.1).mp h.2)⟩
  left_inv h := Subtype.ext (entropyRelative_involutive h.1)
  right_inv h := Subtype.ext (entropyRelative_involutive h.1)
  map_add' h g := Subtype.ext (map_add entropyRelativeMap h.1 g.1)
  map_smul' c h := Subtype.ext (map_smul entropyRelativeMap c h.1)

abbrev NonemptySubset (I : Type*) := {A : Finset I // A.Nonempty}

def extendNonemptyCoordinates (x : NonemptySubset I → K) : SetFunction I K :=
  fun A => if hA : A.Nonempty then x ⟨A, hA⟩ else 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem extendNonemptyCoordinates_empty (x : NonemptySubset I → K) :
    extendNonemptyCoordinates x ∅ = 0 := by
  simp [extendNonemptyCoordinates]

def nonemptyCoordinatesEquiv :
    normalizedEntropySpace (I := I) (K := K) ≃ₗ[K] (NonemptySubset I → K) where
  toFun h A := h.1 A.1
  invFun x := ⟨extendNonemptyCoordinates x, extendNonemptyCoordinates_empty x⟩
  left_inv h := by
    apply Subtype.ext
    funext A
    by_cases hA : A.Nonempty
    · simp [extendNonemptyCoordinates, hA]
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      exact (mem_normalizedEntropySpace h.1).mp h.2 |>.symm
  right_inv x := by
    funext A
    simp [extendNonemptyCoordinates, A.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The manuscript's involution on its actual nonempty-subset coordinates. -/
def nonemptyEntropyRelativeEquiv :
    (NonemptySubset I → K) ≃ₗ[K] (NonemptySubset I → K) :=
  nonemptyCoordinatesEquiv.symm.trans
    (normalizedEntropyRelativeEquiv.trans nonemptyCoordinatesEquiv)

theorem entropyRelative_ratCast (h : SetFunction I ℚ) :
    entropyRelativeMap (fun A => (h A : ℝ)) =
      fun A => (entropyRelativeMap h A : ℝ) := by
  funext A
  simp only [entropyRelativeMap_apply]
  have hs (f : I → ℚ) : ((∑ i ∈ A, f i : ℚ) : ℝ) = ∑ i ∈ A, (f i : ℝ) :=
    map_sum (Rat.castHom ℝ) f A
  simp only [Rat.cast_add, Rat.cast_sub, hs]


/-- An explicit rational linear map whose scalar-extension formula is the
real involution; its inverse has the very same rational formula. -/
theorem entropyRelative_rational_witness :
    ∃ e : SetFunction I ℚ ≃ₗ[ℚ] SetFunction I ℚ,
      (∀ h : SetFunction I ℚ,
        entropyRelativeEquiv (fun A => (h A : ℝ)) = fun A => (e h A : ℝ)) ∧
      (∀ h : SetFunction I ℚ,
        entropyRelativeEquiv.symm (fun A => (h A : ℝ)) = fun A => (e.symm h A : ℝ)) := by
  refine ⟨entropyRelativeEquiv, ?_, ?_⟩
  · exact entropyRelative_ratCast
  · exact entropyRelative_ratCast

end

#print axioms nonemptyCoordinatesEquiv
#print axioms entropyRelative_rational_witness

end EntropyConesInGraphHomomorphismProfiles
