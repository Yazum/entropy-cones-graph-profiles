import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalTotalCorrelation
import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventCone

/-!
# The entropy inequality behind the density extra-ray constraint

All conditioned entropies in this file come from the actual common conditional
law. Conditional independence is an exact finite marginal product identity;
the graph-specific independence proof is supplied separately.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-- Last-increment entropy can only increase when the auxiliary conditioning
is removed. The smaller observation is a deterministic function of the larger. -/
theorem conditionalEntropy_difference_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → A) (Y : Ω → B) (f : A → C) :
    conditionalEntropy w X Y - conditionalEntropy w (f ∘ X) Y ≤
      finiteEntropy (finitePushforward w X) - finiteEntropy (finitePushforward w (f ∘ X)) := by
  have hh := conditionalEntropy_conditioning_le hw X Y (f ∘ X)
  have hred : finiteEntropy (finitePushforward w (fun x => (X x, (Y x, f (X x))))) =
      finiteEntropy (finitePushforward w (fun x => (X x, Y x))) := by
    have hi := finiteEntropy_pushforward_inj (finitePushforward w (fun x => (X x, Y x)))
      (fun z : A × B => (z.1, (z.2, f z.1)))
      (by intro a b hab; exact congrArg (fun z : A × (B × C) => (z.1, z.2.1)) hab)
    rw [finitePushforward_comp] at hi
    exact hi
  have hswap : finiteEntropy (finitePushforward w (fun x => (Y x, f (X x)))) =
      finiteEntropy (finitePushforward w (fun x => (f (X x), Y x))) := by
    have hi := finiteEntropy_pushforward_inj (finitePushforward w (fun x => (f (X x), Y x)))
      (Equiv.prodComm C B) (Equiv.prodComm C B).injective
    rw [finitePushforward_comp] at hi
    exact hi
  have hred2 : finiteEntropy (finitePushforward w (fun x => (X x, f (X x)))) =
      finiteEntropy (finitePushforward w X) := by
    have hi := finiteEntropy_pushforward_inj (finitePushforward w X)
      (fun z : A => (z, f z)) (by intro a b h; exact congrArg Prod.fst h)
    rw [finitePushforward_comp] at hi
    exact hi
  rw [conditionalEntropy_eq_sub hw X (fun x => (Y x, (f ∘ X) x)),
    conditionalEntropy_eq_sub hw X (f ∘ X)] at hh
  dsimp only [Function.comp_apply] at hh
  rw [hred, hswap, hred2] at hh
  rw [conditionalEntropy_eq_sub hw X Y, conditionalEntropy_eq_sub hw (f ∘ X) Y]
  dsimp only [Function.comp_apply]
  linarith

variable {I Ξ : Type*} [Fintype I] [Fintype Ξ]
variable {α : I → Type*} [∀ i, Fintype (α i)]

/-- Source inequality before inserting a particular common event. It follows
from conditional subadditivity, removing conditioning, and the proved KL budget. -/
theorem entropy_le_lastIncrements_add_KL {p r : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hpsum : ∑ x, p x = 1) (hrsum : ∑ x, r x = 1)
    (hs : ∀ x, r x = 0 → p x = 0) (hI : 0 < Fintype.card I)
    (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hXY : Function.Injective (fun x => (restrictObservation X Finset.univ x, Y x)))
    (hind : HasConditionallyIndependentCoordinates r X Y) :
    finiteEntropy p ≤ finiteEntropy (finitePushforward p Y) +
      (∑ i, (entropyVector p X Finset.univ - entropyVector p X (Finset.univ.erase i))) +
      ((Fintype.card I : ℝ) - 1) * finiteKL p r := by
  have hchain : finiteEntropy p = finiteEntropy (finitePushforward p Y) +
      conditionalEntropyVector p X Y Finset.univ := by
    rw [← finiteEntropy_pushforward_inj p (fun x => (restrictObservation X Finset.univ x, Y x)) hXY]
    exact finiteEntropy_pair_chain hp (restrictObservation X Finset.univ) Y
  have hdel := conditionalEntropyVector_deletion_bound hp X Y
  have hKL := conditionalTotalCorrelation_le_KL hp hr hpsum hrsum hs X Y hind
  have hlast : (∑ i, (conditionalEntropyVector p X Y Finset.univ -
      conditionalEntropyVector p X Y (Finset.univ.erase i))) ≤
      ∑ i, (entropyVector p X Finset.univ - entropyVector p X (Finset.univ.erase i)) := by
    apply Finset.sum_le_sum
    intro i _
    exact conditionalEntropy_difference_le hp (restrictObservation X Finset.univ) Y
      (fun (z : ∀ j : (Finset.univ : Finset I), α j.1) (j : Finset.univ.erase i) =>
        z ⟨j.1, Finset.mem_univ j.1⟩)
  have hc : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I from hI)
  have hmul := mul_le_mul_of_nonneg_left hKL (sub_nonneg.mpr hc)
  linarith

/-- A uniform finite law conditioned on an event has entropy `log M + log π`. -/
theorem finiteEntropy_conditioned_uniform [Nonempty Ω] {E : Finset Ω}
    (hE : 0 < finiteMass (uniformFiniteWeight Ω) E) :
    finiteEntropy (conditionedWeight (uniformFiniteWeight Ω) E) =
      Real.log (Fintype.card Ω) + Real.log (finiteMass (uniformFiniteWeight Ω) E) := by
  have hKL := finiteKL_conditionedWeight hE
  rw [finiteKL_eq_neg_entropy_sub
    (fun x hx => ((uniformFiniteWeight_pos (Ω := Ω) x).ne' hx).elim)] at hKL
  have hlog : finiteExpectation (conditionedWeight (uniformFiniteWeight Ω) E)
      (fun x => Real.log (uniformFiniteWeight Ω x)) = -Real.log (Fintype.card Ω) := by
    simp only [uniformFiniteWeight, one_div, Real.log_inv]
    exact finiteExpectation_const _ (conditionedWeight_sum hE) _
  rw [hlog] at hKL
  linarith

/-- The precise entropy inequality for a genuine common conditional law in a
uniform finite sample space; no cone-limit witness is substituted for the law. -/
theorem uniformLaw_lastIncrement_bound [Nonempty Ω]
    (hI : 0 < Fintype.card I) (X : Ω → ∀ i, α i) (Y : Ω → Ξ)
    (hXY : Function.Injective (fun x => (restrictObservation X Finset.univ x, Y x)))
    (hind : HasConditionallyIndependentCoordinates (uniformFiniteWeight Ω) X Y)
    {E : Finset Ω} (hE : 0 < finiteMass (uniformFiniteWeight Ω) E) :
    Real.log (Fintype.card Ω) + (Fintype.card I : ℝ) * Real.log (finiteMass (uniformFiniteWeight Ω) E) ≤
      Real.log (Fintype.card Ξ) +
      ∑ i, (entropyVector (conditionedWeight (uniformFiniteWeight Ω) E) X Finset.univ -
        entropyVector (conditionedWeight (uniformFiniteWeight Ω) E) X (Finset.univ.erase i)) := by
  have hw (x : Ω) : 0 ≤ uniformFiniteWeight Ω x := (uniformFiniteWeight_pos x).le
  have hq := conditionedWeight_nonneg hw hE
  have hqsum := conditionedWeight_sum hE
  have hh := entropy_le_lastIncrements_add_KL hq hw hqsum uniformFiniteWeight_sum
    (fun x hx => by simp [conditionedWeight, hx]) hI X Y hXY hind
  rw [finiteEntropy_conditioned_uniform hE, finiteKL_conditionedWeight hE] at hh
  have hHY := finiteEntropy_le_log_card (finitePushforward_nonneg hq Y)
    (by simpa using hqsum)
  nlinarith

#print axioms conditionalEntropy_difference_le
#print axioms entropy_le_lastIncrements_add_KL
#print axioms uniformLaw_lastIncrement_bound

end

end EntropyConesInGraphHomomorphismProfiles



