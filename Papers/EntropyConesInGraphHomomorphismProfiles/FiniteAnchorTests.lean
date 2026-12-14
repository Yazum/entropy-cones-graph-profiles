import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteHostTests
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteKernelTests
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyFaces
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredHomFibers

/-! # A finite list of actual positive anchor-fiber laws

Every host of each order up to N is included, as is every positive anchor
tuple in that host. Zero tuples are left to the proved zero-mass graph rule.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section
open AnchoredTemplateGluing

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]

def anchorCoordinateVariables (H : SimpleGraph V) (A : Set V) (r : I ↪ V)
    (G : SimpleGraph W) (y : A → W) (f : AnchorHom H A G y) (i : I) : W := f.val (r i)

def anchorKernelQ (H : SimpleGraph V) (A : Set V) (r : I ↪ V)
    (G : SimpleGraph W) (y : A → W) (S : NonemptySubset I) : ℝ :=
  marginalLogSecondMoment (uniformFiniteWeight (AnchorHom H A G y))
    (anchorCoordinateVariables H A r G y) (fun _ => uniformFiniteWeight W) S.1

def anchorKernelFactors (H : SimpleGraph V) (A : Set V) (r : I ↪ V)
    (G : SimpleGraph W) (y : A → W) : NonemptySubset I → AnchorHom H A G y → ℝ :=
  marginalObservationFactor (uniformFiniteWeight (AnchorHom H A G y))
    (anchorCoordinateVariables H A r G y) (fun _ => uniformFiniteWeight W)

def anchorKernelU (H : SimpleGraph V) (A : Set V) (r : I ↪ V)
    (G : SimpleGraph W) (y : A → W) : ℝ :=
  momentPenaltyU (uniformFiniteWeight (AnchorHom H A G y)) (anchorKernelFactors H A r G y)

def anchorKernelV (H : SimpleGraph V) (A : Set V) (r : I ↪ V)
    (G : SimpleGraph W) (y : A → W) : ℝ :=
  momentPenaltyV (uniformFiniteWeight (AnchorHom H A G y)) (anchorKernelFactors H A r G y)

theorem anchorKernel_common_bounds (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (A : Set V) (r : I ↪ V) (G : SimpleGraph W) [Nonempty W]
    (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) (hI : 0 < Fintype.card I) :
    ∃ d ∈ nonemptyRelativeEntropyCone, ∀ S : NonemptySubset I,
      anchorKernelQ H A r G y S - anchorKernelU H A r G y ≤ d S ∧
      d S ≤ anchorKernelQ H A r G y S + anchorKernelV H A r G y := by
  letI : Nonempty (AnchorHom H A G y) := Nat.card_pos_iff.mp hM |>.1
  obtain ⟨d, hd, hb⟩ := common_relativeEntropyCone_bounds hMC
    (fun f : AnchorHom H A G y => (uniformFiniteWeight_pos f).le)
    uniformFiniteWeight_sum (anchorCoordinateVariables H A r G y)
    (fun _ => uniformFiniteWeight W) (fun _ w => uniformFiniteWeight_pos w)
    (fun _ => uniformFiniteWeight_sum) hI
  refine ⟨restrictNonemptyLinear d, ?_, hb⟩
  change extendNonemptyLinear (restrictNonemptyLinear d) ∈ relativeEntropyCone
  rwa [extend_restrict_normalized d (relativeEntropyCone_normalized hd)]

theorem anchorKernel_penalties_nonneg
    (H : SimpleGraph V) (A : Set V) (r : I ↪ V) (G : SimpleGraph W) [Nonempty W]
    (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) (hI : 0 < Fintype.card I) :
    0 ≤ anchorKernelU H A r G y ∧ 0 ≤ anchorKernelV H A r G y := by
  letI : Nonempty (AnchorHom H A G y) := Nat.card_pos_iff.mp hM |>.1
  exact marginalMoment_penalties_nonneg
    (fun f : AnchorHom H A G y => (uniformFiniteWeight_pos f).le) uniformFiniteWeight_sum
    (anchorCoordinateVariables H A r G y) (fun _ => uniformFiniteWeight W)
    (fun _ w => uniformFiniteWeight_pos w) hI

abbrev FinitePositiveAnchorIndex (N : ℕ) (H : SimpleGraph V) (A : Set V) :=
  (i : FiniteHostTestIndex N) ×
    {y : A → Fin (i.1.1 + 1) // 0 < Nat.card (AnchorHom H A (finiteHostTestGraph i) y)}

instance finitePositiveAnchorIndex_fintype (N : ℕ) (H : SimpleGraph V) (A : Set V) :
    Fintype (FinitePositiveAnchorIndex N H A) := Fintype.ofFinite _

/-- A rational inequality passes every positive anchor tuple in every listed
host, while strictly failing at a point of the relative entropy cone. -/
theorem finiteAnchorTests_rational_failure
    (hMC : TightModularInput) (hNP : AlmostEntropicFourNonpolyhedral)
    (H : SimpleGraph V) (A : Set V) (r : Fin 4 ↪ V) (N : ℕ) :
    ∃ g : NonemptySubset (Fin 4) → ℚ,
      (∀ (i : FiniteHostTestIndex N) (y : A → Fin (i.1.1 + 1)),
        0 < Nat.card (AnchorHom H A (finiteHostTestGraph i) y) →
        coordinateDot (fun S => (g S : ℝ)) (anchorKernelQ H A r (finiteHostTestGraph i) y) ≤
          positiveCoefficientMass (fun S => (g S : ℝ)) * anchorKernelU H A r (finiteHostTestGraph i) y +
          negativeCoefficientMass (fun S => (g S : ℝ)) * anchorKernelV H A r (finiteHostTestGraph i) y) ∧
      ∃ x ∈ nonemptyRelativeEntropyCone, 0 < coordinateDot (fun S => (g S : ℝ)) x := by
  let C := nonemptyRelativeEntropyProperCone (I := Fin 4)
  have hC : (C : Set (NonemptySubset (Fin 4) → ℝ)) = nonemptyRelativeEntropyCone := by
    ext x
    exact mem_nonemptyRelativeEntropyProperCone (hMC 4 (by decide)) x
  let T := FinitePositiveAnchorIndex N H A
  let q : T → NonemptySubset (Fin 4) → ℝ :=
    fun t => anchorKernelQ H A r (finiteHostTestGraph t.1) t.2.1
  let U : T → ℝ := fun t => anchorKernelU H A r (finiteHostTestGraph t.1) t.2.1
  let Vp : T → ℝ := fun t => anchorKernelV H A r (finiteHostTestGraph t.1) t.2.1
  have hOrth : ∀ x ∈ C, ∀ S, 0 ≤ x S := by
    intro x hx S
    change x ∈ (C : Set (NonemptySubset (Fin 4) → ℝ)) at hx
    rw [hC] at hx
    have hh := relativeEntropyCone_nonneg hx S.1
    change 0 ≤ extendNonemptyCoordinates x S.1 at hh
    simpa only [extendNonemptyCoordinates, dif_pos S.2] using hh
  have hCNP : ¬ IsPolyhedralCone (C : Set (NonemptySubset (Fin 4) → ℝ)) := by
    rw [hC]
    exact nonemptyRelativeEntropyFour_nonpolyhedral hMC hNP
  have hw : ∀ t, ∃ d ∈ C, ∀ S, q t S - U t ≤ d S ∧ d S ≤ q t S + Vp t := by
    intro t
    change ∃ d ∈ (C : Set (NonemptySubset (Fin 4) → ℝ)), ∀ S, q t S - U t ≤ d S ∧ d S ≤ q t S + Vp t
    rw [hC]
    exact anchorKernel_common_bounds (hMC 4 (by decide)) H A r (finiteHostTestGraph t.1)
      t.2.1 t.2.2 (by decide)
  obtain ⟨g, hg, x, hx, hpos⟩ := finiteKernelTests_rational_failure C hOrth hCNP q U Vp hw
  refine ⟨g, ?_, x, ?_, hpos⟩
  · intro i y hy
    exact hg ⟨i, y, hy⟩
  · change x ∈ (C : Set (NonemptySubset (Fin 4) → ℝ)) at hx
    rwa [hC] at hx

end

#print axioms anchorKernel_common_bounds
#print axioms finiteAnchorTests_rational_failure

end EntropyConesInGraphHomomorphismProfiles



