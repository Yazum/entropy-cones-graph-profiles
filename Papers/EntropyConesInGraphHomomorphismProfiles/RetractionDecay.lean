import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionTwoFactors
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteMapSupportCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform decay for a fixed retraction on a fourth-power number of vertices

The source's two regimes for the image size give this slightly coarser common
bound along the cofinal sequence `n = t^4`.  Restricting to this sequence does
not change the prescribed-pattern existence assertion.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

/-- The two elementary fiber estimates imply a uniform loss of binary coordinates. -/
theorem retraction_coordinate_loss {t a s u d c : ℝ}
    (ht : 2 ≤ t) (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hn : a + s = t ^ 4) (hus : u ≤ s)
    (hsq : a ^ 2 ≤ 2 * u * d) (hpairs : u * (s - 1) ≤ 2 * c) :
    a * t / 4 ≤ d + c := by
  by_cases hs : t ^ 2 ≤ s
  · have hs1 : 0 ≤ s - 1 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_right hsq hs1
    have h₂ := mul_le_mul_of_nonneg_left hpairs (show 0 ≤ 2 * d by positivity)
    have hdc : a ^ 2 * (s - 1) ≤ (d + c) ^ 2 := by
      nlinarith [sq_nonneg (d - c)]
    have hsmall : 0 ≤ s - 1 - t ^ 2 / 16 := by nlinarith
    have hprod := mul_nonneg (sq_nonneg a) hsmall
    have hsq' : (a * t / 4) ^ 2 ≤ (d + c) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq'
  · have hst : s ≤ t ^ 2 := le_of_lt (lt_of_not_ge hs)
    have htpoly : 0 ≤ 2 * t ^ 2 - t - 2 := by nlinarith
    have htprod := mul_nonneg (sq_nonneg t) htpoly
    have hta : t ^ 3 ≤ 2 * a := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hta ha
    have h₂ := mul_le_mul_of_nonneg_right (hus.trans hst) hd
    have hcancel : (a * t) * t ^ 2 ≤ (4 * d) * t ^ 2 := by nlinarith
    have hat : a * t ≤ 4 * d :=
      (mul_le_mul_iff_left₀ (show 0 < t ^ 2 by positivity)).mp hcancel
    linarith

variable {V : Type*} [Fintype V]

theorem movedCount_eq_card_sub_fixedVertex (f : V → V) :
    movedCount f = Nat.card V - Nat.card (FixedVertex f) := by
  unfold movedCount FixedVertex
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_subtype_compl (fun v : V => f v = v))

theorem largeVertexFiber_card_le_fixedVertex (f : V → V) :
    Nat.card (LargeVertexFiber f) ≤ Nat.card (FixedVertex f) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem retraction_coordinate_loss_nat (f : V → V) (hf : ∀ x, f (f x) = f x)
    (t : ℕ) (ht : 2 ≤ t) (hn : Nat.card V = t ^ 4) :
    (movedCount f : ℝ) * t / 4 ≤
      (Nat.card (WithinEdge f) : ℝ) + Nat.card (ActivePair f hf) := by
  have hfixed : Nat.card (FixedVertex f) ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hsum : movedCount f + Nat.card (FixedVertex f) = t ^ 4 := by
    rw [movedCount_eq_card_sub_fixedVertex, Nat.sub_add_cancel hfixed, hn]
  have hsq := excess_sq_le_twice_large_fibers_within f hf
  rw [← movedCount_eq_card_sub_fixedVertex] at hsq
  have hpairs := large_fibers_mul_fixed_sub_one_le_twice_active f hf
  have hpairs' :
      (Nat.card (LargeVertexFiber f) : ℝ) * ((Nat.card (FixedVertex f) : ℝ) - 1) ≤
        2 * (Nat.card (ActivePair f hf) : ℝ) := by
    by_cases hfixed0 : Nat.card (FixedVertex f) = 0
    · simp only [hfixed0, Nat.cast_zero, zero_sub, mul_neg, mul_one]
      linarith [(show (0 : ℝ) ≤ Nat.card (LargeVertexFiber f) by positivity),
        (show (0 : ℝ) ≤ Nat.card (ActivePair f hf) by positivity)]
    · have hcast : (Nat.card (LargeVertexFiber f) : ℝ) *
          ((Nat.card (FixedVertex f) - 1 : ℕ) : ℝ) ≤
            2 * (Nat.card (ActivePair f hf) : ℝ) := by exact_mod_cast hpairs
      simpa only [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hfixed0), Nat.cast_one] using hcast
  exact retraction_coordinate_loss (by exact_mod_cast ht) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hsum)
    (by exact_mod_cast largeVertexFiber_card_le_fixedVertex f) hsq hpairs'

/-- A fixed positive constant, used only for the random existence proof. -/
noncomputable def retractionDecayConstant : ℝ := -Real.log (3 / 4) / 4

theorem retractionDecayConstant_pos : 0 < retractionDecayConstant := by
  unfold retractionDecayConstant
  have h : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

theorem probability_endomorphism_le_exp_fourth (f : V → V)
    (hf : ∀ x, f (f x) = f x) (t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) :
    probability (IsEndomorphismMap f) ≤
      Real.exp (-retractionDecayConstant * (movedCount f : ℝ) * t) := by
  have hcoords := retraction_coordinate_loss_nat f hf t ht hn
  have hlog : Real.log (3 / 4 : ℝ) ≤ 0 :=
    (Real.log_neg (by norm_num) (by norm_num)).le
  calc
    probability (IsEndomorphismMap f) ≤
        (1 / 2 : ℝ) ^ Nat.card (WithinEdge f) *
          (3 / 4 : ℝ) ^ Nat.card (ActivePair f hf) :=
      probability_endomorphism_le_two_factors f hf
    _ ≤ (3 / 4 : ℝ) ^ Nat.card (WithinEdge f) *
          (3 / 4 : ℝ) ^ Nat.card (ActivePair f hf) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) _)
        (by positivity)
    _ = (3 / 4 : ℝ) ^ (Nat.card (WithinEdge f) + Nat.card (ActivePair f hf)) :=
      (pow_add _ _ _).symm
    _ = Real.exp (((Nat.card (WithinEdge f) : ℝ) +
        Nat.card (ActivePair f hf)) * Real.log (3 / 4)) := by
      rw [← Nat.cast_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (-retractionDecayConstant * (movedCount f : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hcoords hlog
      unfold retractionDecayConstant
      nlinarith

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

