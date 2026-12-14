import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredKernelMoments

/-!
# The source's finite rooted kernel at a fixed anchor tuple

Integrating the nonroot, nonanchor vertices against the finite uniform host
law is exactly the extension-fiber count divided by `n^internal`. The kernel
may vanish. Its total mass and its normalized root distribution agree with
the actual anchor Hom-fiber interfaces used in the moment proof.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V W : Type*}

abbrev AnchorRootFiber (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) :=
  {f : AnchorHom H A G y // anchorRootObservation H A G y R f = x}

def rootFiberInterior (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) (f : AnchorRootFiber H A R G y x) :
    ↥((A ∪ R)ᶜ) → W := fun v => f.val.val v.val

theorem rootFiberInterior_injective (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) :
    Function.Injective (rootFiberInterior H A R G y x) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  ext v
  by_cases ha : v ∈ A
  · exact (f.val.property ⟨v, ha⟩).trans (g.val.property ⟨v, ha⟩).symm
  · by_cases hr : v ∈ R
    · exact (congrFun f.property ⟨v, hr⟩).trans (congrFun g.property ⟨v, hr⟩).symm
    · exact congrFun h ⟨v, fun hv => hv.elim ha hr⟩

/-- The rooted kernel `K_y` is a true finite conditional extension integral. -/
noncomputable def anchorRootKernel (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) : ℝ :=
  (Nat.card (AnchorRootFiber H A R G y x) : ℝ) /
    (Nat.card W : ℝ) ^ Nat.card ↥((A ∪ R)ᶜ)

theorem anchorRootKernel_nonneg (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) : 0 ≤ anchorRootKernel H A R G y x := by
  unfold anchorRootKernel
  positivity

variable [Fintype V] [Fintype W]

theorem rootFiber_count_le_internal_assignments (H : SimpleGraph V) (A R : Set V)
    (G : SimpleGraph W) (y : A → W) (x : R → W) :
    Nat.card (AnchorRootFiber H A R G y x) ≤
      Nat.card W ^ Nat.card ↥((A ∪ R)ᶜ) := by
  have h := Nat.card_le_card_of_injective _ (rootFiberInterior_injective H A R G y x)
  simpa only [Nat.card_fun] using h

theorem anchorRootKernel_le_one (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) (x : R → W) : anchorRootKernel H A R G y x ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast rootFiber_count_le_internal_assignments H A R G y x

theorem rootFiber_count_sum (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W)
    (y : A → W) :
    (∑ x : R → W, Nat.card (AnchorRootFiber H A R G y x)) = Nat.card (AnchorHom H A G y) := by
  simpa only [finiteFiberCount, Fintype.card_eq_nat_card] using
    finiteFiberCount_sum (anchorRootObservation H A G y R)

theorem uniform_root_weight (R : Set V) (x : R → W) :
    uniformFiniteWeight (R → W) x = 1 / (Nat.card W : ℝ) ^ Nat.card R := by
  simp only [uniformFiniteWeight, Fintype.card_eq_nat_card, Nat.card_fun, Nat.cast_pow]

/-- The integral of `K_y` is the correctly normalized anchor-fiber mass. -/
theorem anchorRootKernel_mass [Nonempty W] (H : SimpleGraph V) (A R : Set V)
    (G : SimpleGraph W) (y : A → W) (hAR : Disjoint A R) :
    finiteExpectation (uniformFiniteWeight (R → W)) (anchorRootKernel H A R G y) =
      anchorMass H A G y := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [finiteExpectation, uniform_root_weight, ← Finset.mul_sum,
    anchorRootKernel, ← Finset.sum_div, ← Nat.cast_sum, rootFiber_count_sum]
  rw [anchorMass, card_nonanchors_split A R hAR, pow_add]
  field_simp

omit [Fintype V] in
theorem anchorMass_eq_zero_iff [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) :
    anchorMass H A G y = 0 ↔ Nat.card (AnchorHom H A G y) = 0 := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [anchorMass, div_eq_zero_iff, pow_ne_zero _ hn, or_false, Nat.cast_eq_zero]

theorem anchorRootKernel_eq_zero_of_anchor_count_zero (H : SimpleGraph V) (A R : Set V)
    (G : SimpleGraph W) (y : A → W) (hM : Nat.card (AnchorHom H A G y) = 0)
    (x : R → W) : anchorRootKernel H A R G y x = 0 := by
  have hc : Nat.card (AnchorRootFiber H A R G y x) ≤ Nat.card (AnchorHom H A G y) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hz : Nat.card (AnchorRootFiber H A R G y x) = 0 := by omega
  simp only [anchorRootKernel, hz, Nat.cast_zero, zero_div]

theorem anchorRootKernel_eq_zero_of_mass_zero [Nonempty W]
    (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W) (y : A → W)
    (hM : anchorMass H A G y = 0) : anchorRootKernel H A R G y = 0 := by
  funext x
  exact anchorRootKernel_eq_zero_of_anchor_count_zero H A R G y
    ((anchorMass_eq_zero_iff H A G y).mp hM) x

/-- The normalized kernel has precisely the root law used in the moment identities. -/
theorem anchorRootKernel_eq_mass_mul_marginalDensity [Nonempty W]
    (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W) (y : A → W)
    (hAR : Disjoint A R) (hM : 0 < Nat.card (AnchorHom H A G y)) (x : R → W) :
    anchorRootKernel H A R G y x =
      anchorMass H A G y * anchorMarginalDensity H A G y R x := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hm : (Nat.card (AnchorHom H A G y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [anchorRootKernel, anchorMass, anchorMarginalDensity, anchorRootProbability,
    finitePushforward_uniform, finiteFiberCount, Fintype.card_eq_nat_card]
  rw [card_nonanchors_split A R hAR, pow_add]
  field_simp

theorem normalized_anchorRootKernel_law [Nonempty W]
    (H : SimpleGraph V) (A R : Set V) (G : SimpleGraph W) (y : A → W)
    (hAR : Disjoint A R) (hM : 0 < Nat.card (AnchorHom H A G y)) (x : R → W) :
    uniformFiniteWeight (R → W) x * anchorRootKernel H A R G y x / anchorMass H A G y =
      anchorRootProbability H A G y R x := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hm : anchorMass H A G y ≠ 0 := (anchorMass_pos H A G y hM).ne'
  rw [uniform_root_weight, anchorRootKernel_eq_mass_mul_marginalDensity H A R G y hAR hM x,
    anchorMarginalDensity]
  field_simp

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

