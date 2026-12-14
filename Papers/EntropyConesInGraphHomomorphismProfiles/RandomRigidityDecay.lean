import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionDecay
import Papers.EntropyConesInGraphHomomorphismProfiles.AutomorphismProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Vanishing probability of nontrivial endomorphisms

Both branches of the source's random argument are summed along the cofinal
sequence of graph orders `t^4`. The common geometric ratio is a polynomial
times a decaying exponential.
-/

open scoped Classical BigOperators
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*} [Fintype V]

abbrev IdempotentsMoving (V : Type*) (a : ℕ) :=
  {f : MapsMoving V a // ∀ x, f.val (f.val x) = f.val x}

theorem card_idempotentsMoving_le (a : ℕ) :
    Nat.card (IdempotentsMoving V a) ≤ Nat.card V ^ (2 * a) :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (card_mapsMoving_le (V := V) a)

noncomputable def rigidityRatio (t : ℕ) : ℝ :=
  (t : ℝ) ^ 8 * Real.exp (-retractionDecayConstant * t)

theorem rigidityRatio_nonneg (t : ℕ) : 0 ≤ rigidityRatio t := by
  unfold rigidityRatio
  positivity

theorem count_times_decay_eq (t a : ℕ) :
    ((t ^ 4 : ℕ) : ℝ) ^ (2 * a) *
        Real.exp (-retractionDecayConstant * (a : ℝ) * t) = rigidityRatio t ^ a := by
  rw [rigidityRatio, mul_pow, ← Real.exp_nat_mul, Nat.cast_pow, ← pow_mul, ← pow_mul]
  congr 1
  · congr 1
    omega
  · congr 1
    ring

theorem probability_exists_idempotent_moving_le (a t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) :
    probability (fun G => ∃ f : IdempotentsMoving V a, IsEndomorphismMap f.val.val G) ≤
      rigidityRatio t ^ a := by
  let B := Real.exp (-retractionDecayConstant * (a : ℝ) * t)
  calc
    _ ≤ ∑ f : IdempotentsMoving V a, probability (IsEndomorphismMap f.val.val) :=
      probability_exists_le_sum _
    _ ≤ ∑ _f : IdempotentsMoving V a, B := Finset.sum_le_sum fun f _ => by
      simpa only [f.val.property, B] using
        probability_endomorphism_le_exp_fourth f.val.val f.property t ht hn
    _ = (Nat.card (IdempotentsMoving V a) : ℝ) * B := by
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ (Nat.card V : ℝ) ^ (2 * a) * B := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast card_idempotentsMoving_le (V := V) a
    _ = _ := by rw [hn]; exact count_times_decay_eq t a

theorem retractionDecayConstant_le_half_log_two :
    retractionDecayConstant ≤ Real.log 2 / 2 := by
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  have h2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog
  unfold retractionDecayConstant
  linarith

theorem fourth_order_gap (t : ℕ) (ht : 2 ≤ t) :
    (t : ℝ) ≤ ((t ^ 4 : ℕ) : ℝ) / 2 - 1 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hmul := mul_nonneg (show (0 : ℝ) ≤ (t : ℝ) ^ 2 by positivity)
    (show 0 ≤ (t : ℝ) ^ 2 - 1 by nlinarith)
  push_cast
  nlinarith

theorem probability_exists_permutation_moving_le_fourth (a t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) :
    probability (fun G => ∃ σ : PermutationsMoving V a, IsEndomorphismMap σ.val G) ≤
      rigidityRatio t ^ a := by
  refine (probability_exists_permutation_moving_le (V := V) a).trans ?_
  rw [← count_times_decay_eq t a, ← hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hgap : (t : ℝ) ≤ (Nat.card V : ℝ) / 2 - 1 := hn ▸ fourth_order_gap t ht
  have h := mul_le_mul_of_nonneg_left hgap retractionDecayConstant_pos.le
  have h' := mul_le_mul_of_nonneg_right retractionDecayConstant_le_half_log_two
    (show 0 ≤ (Nat.card V : ℝ) / 2 - 1 by
      exact (Nat.cast_nonneg t).trans hgap)
  have h'' := mul_le_mul_of_nonneg_right (h.trans h') (Nat.cast_nonneg a)
  nlinarith

/-- A nonidentity idempotent vertex map which preserves the random graph. -/
def NontrivialRetraction (G : SimpleGraph V) : Prop :=
  ∃ f : V → V, (∀ x, f (f x) = f x) ∧ 0 < movedCount f ∧ IsEndomorphismMap f G

/-- A nonidentity permutation which preserves the random graph. -/
def NontrivialAutomorphism (G : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, 0 < movedCount σ ∧ IsEndomorphismMap σ G

theorem probability_nontrivialRetraction_le_sum (t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) :
    probability (NontrivialRetraction (V := V)) ≤
      ∑ a ∈ Finset.Ico 1 (Nat.card V + 1), rigidityRatio t ^ a := by
  have hsub : ∀ G, NontrivialRetraction G →
      ∃ a ∈ Finset.Ico 1 (Nat.card V + 1),
        ∃ f : IdempotentsMoving V a, IsEndomorphismMap f.val.val G := by
    rintro G ⟨f, hf, hm, hG⟩
    exact ⟨movedCount f, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_of_le (movedCount_le_card f)⟩,
      ⟨⟨⟨f, rfl⟩, hf⟩, hG⟩⟩
  exact (probability_mono hsub).trans
    ((probability_exists_mem_le_sum _ _).trans (Finset.sum_le_sum fun a _ =>
      probability_exists_idempotent_moving_le a t ht hn))

theorem probability_nontrivialAutomorphism_le_sum (t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) :
    probability (NontrivialAutomorphism (V := V)) ≤
      ∑ a ∈ Finset.Ico 1 (Nat.card V + 1), rigidityRatio t ^ a := by
  have hsub : ∀ G, NontrivialAutomorphism G →
      ∃ a ∈ Finset.Ico 1 (Nat.card V + 1),
        ∃ σ : PermutationsMoving V a, IsEndomorphismMap σ.val G := by
    rintro G ⟨σ, hm, hG⟩
    exact ⟨movedCount σ, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_of_le (movedCount_le_card σ)⟩,
      ⟨⟨σ, rfl⟩, hG⟩⟩
  exact (probability_mono hsub).trans
    ((probability_exists_mem_le_sum _ _).trans (Finset.sum_le_sum fun a _ =>
      probability_exists_permutation_moving_le_fourth a t ht hn))

theorem probability_bad_endomorphism_le (t : ℕ) (ht : 2 ≤ t)
    (hn : Nat.card V = t ^ 4) (hq : rigidityRatio t < 1) :
    probability (fun G : SimpleGraph V =>
      NontrivialRetraction G ∨ NontrivialAutomorphism G) ≤
        2 * (rigidityRatio t / (1 - rigidityRatio t)) := by
  have hs : (∑ a ∈ Finset.Ico 1 (Nat.card V + 1), rigidityRatio t ^ a) ≤
      rigidityRatio t / (1 - rigidityRatio t) := by
    simpa only [pow_one] using
      (geom_sum_Ico_le_of_lt_one (m := 1) (n := Nat.card V + 1) (rigidityRatio_nonneg t) hq)
  have h₁ := (probability_nontrivialRetraction_le_sum t ht hn).trans hs
  have h₂ := (probability_nontrivialAutomorphism_le_sum t ht hn).trans hs
  have h := probability_union_le (NontrivialRetraction (V := V)) NontrivialAutomorphism
  linarith

theorem tendsto_rigidityRatio :
    Tendsto rigidityRatio atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 : ℝ)
    retractionDecayConstant retractionDecayConstant_pos).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun t : ℕ => (t : ℝ) ^ 8 * Real.exp (-retractionDecayConstant * t))
    atTop (nhds 0)
  convert h using 1
  ext t
  dsimp only [Function.comp_apply]
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]

theorem tendsto_probability_bad_endomorphism_fourth :
    Tendsto (fun t : ℕ => probability (fun G : SimpleGraph (Fin (t ^ 4)) =>
      NontrivialRetraction G ∨ NontrivialAutomorphism G)) atTop (nhds 0) := by
  have hlim : Tendsto (fun t => 2 * (rigidityRatio t / (1 - rigidityRatio t)))
      atTop (nhds 0) := by
    convert tendsto_const_nhds.mul
      (tendsto_rigidityRatio.div (tendsto_const_nhds.sub tendsto_rigidityRatio)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)) using 1; norm_num
  apply squeeze_zero' (Eventually.of_forall fun _ => probability_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop 2, tendsto_rigidityRatio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht hq
  exact probability_bad_endomorphism_le t ht (by simp) hq

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

