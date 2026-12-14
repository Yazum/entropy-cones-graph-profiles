import Papers.EntropyConesInGraphHomomorphismProfiles.CommonNeighborProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing failure probability for connectivity after bounded deletion -/

open scoped Classical BigOperators
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*}

def smallDeletedCode (k : ℕ) (D : SmallDeletedSets V k) :
    Σ j : Fin k, {D : Finset V // D.card = j.val} :=
  ⟨⟨D.val.card, D.property⟩, ⟨D.val, rfl⟩⟩

theorem smallDeletedCode_injective (k : ℕ) :
    Function.Injective (smallDeletedCode (V := V) k) := by
  intro D E h
  apply Subtype.ext
  exact congrArg (fun p : Σ j : Fin k, {D : Finset V // D.card = j.val} => p.2.val) h

variable [Fintype V]

theorem card_smallDeletedSets_le (k : ℕ) (hn : 1 ≤ Nat.card V) :
    Nat.card (SmallDeletedSets V k) ≤ k * Nat.card V ^ k := by
  calc
    _ ≤ Nat.card (Σ j : Fin k, {D : Finset V // D.card = j.val}) :=
      Nat.card_le_card_of_injective _ (smallDeletedCode_injective k)
    _ = ∑ j : Fin k, (Nat.card V).choose j.val := by
      rw [Nat.card_sigma]
      congr 1
      funext j
      simp only [Nat.card_eq_fintype_card, Fintype.card_finset_len]
    _ ≤ ∑ _j : Fin k, Nat.card V ^ k := Finset.sum_le_sum fun j _ =>
      (Nat.choose_le_pow _ _).trans (pow_le_pow_right₀ hn (Nat.le_of_lt j.isLt))
    _ = _ := by simp

theorem card_distinctEndpoints_le :
    Nat.card (DistinctEndpoints V) ≤ Nat.card V ^ 2 := by
  calc
    _ ≤ Nat.card (V × V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by rw [Nat.card_prod, pow_two]

noncomputable def connectivityEnvelope (k n : ℕ) : ℝ :=
  (k : ℝ) * (n : ℝ) ^ (k + 2) * Real.exp (Real.log (3 / 4) * (n : ℝ) / 2)

theorem connectivityEnvelope_nonneg (k n : ℕ) : 0 ≤ connectivityEnvelope k n := by
  unfold connectivityEnvelope
  positivity

theorem probability_commonNeighborFailure_le (k : ℕ) (hn : 2 * (k + 2) ≤ Nat.card V) :
    probability (CommonNeighborFailure (V := V) k) ≤ connectivityEnvelope k (Nat.card V) := by
  let B := Real.exp (Real.log (3 / 4) * (Nat.card V : ℝ) / 2)
  have hsmall : (Nat.card (SmallDeletedSets V k) : ℝ) ≤
      (k : ℝ) * (Nat.card V : ℝ) ^ k := by
    exact_mod_cast card_smallDeletedSets_le (V := V) k (by omega)
  have hpair : (Nat.card (DistinctEndpoints V) : ℝ) ≤ (Nat.card V : ℝ) ^ 2 := by
    exact_mod_cast card_distinctEndpoints_le (V := V)
  calc
    _ ≤ ∑ D : SmallDeletedSets V k,
        probability (fun G => ∃ p : DistinctEndpoints V, NoCommonNeighbor D.val p.val.1 p.val.2 G) :=
      probability_exists_le_sum _
    _ ≤ ∑ D : SmallDeletedSets V k, ∑ p : DistinctEndpoints V,
        probability (NoCommonNeighbor D.val p.val.1 p.val.2) :=
      Finset.sum_le_sum fun _ _ => probability_exists_le_sum _
    _ ≤ ∑ _D : SmallDeletedSets V k, ∑ _p : DistinctEndpoints V, B :=
      Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun p _ =>
        probability_noCommonNeighbor_le_exp D.val p.val.1 p.val.2 p.property k D.property hn
    _ = (Nat.card (SmallDeletedSets V k) : ℝ) *
        ((Nat.card (DistinctEndpoints V) : ℝ) * B) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    _ ≤ ((k : ℝ) * (Nat.card V : ℝ) ^ k) * ((Nat.card V : ℝ) ^ 2 * B) :=
      mul_le_mul hsmall (mul_le_mul_of_nonneg_right hpair (Real.exp_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by
      unfold connectivityEnvelope B
      rw [pow_add]
      ring

theorem tendsto_connectivityEnvelope (k : ℕ) :
    Tendsto (connectivityEnvelope k) atTop (nhds 0) := by
  let c : ℝ := -Real.log (3 / 4) / 2
  have hc : 0 < c := by
    have h := Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    dsimp only [c]
    linarith
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 2 : ℕ) : ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ (k + 2) *
      Real.exp (Real.log (3 / 4) * (n : ℝ) / 2)) atTop (nhds 0) := by
    convert h using 1
    ext n
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast]
    congr 1
    congr 1
    dsimp only [c]
    ring
  convert (tendsto_const_nhds (x := (k : ℝ))).mul h' using 1
  · ext n
    simp only [connectivityEnvelope]
    ring
  · simp

theorem tendsto_probability_commonNeighborFailure (k : ℕ) :
    Tendsto (fun n : ℕ => probability (CommonNeighborFailure (V := Fin n) k))
      atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => probability_nonneg _) _ (tendsto_connectivityEnvelope k)
  filter_upwards [eventually_ge_atTop (2 * (k + 2))] with n hn
  simpa only [Nat.card_fin] using probability_commonNeighborFailure_le (V := Fin n) k (by simpa using hn)

theorem probability_not_vertexConnectedAtLeast_le (k : ℕ) (hn : k ≤ Nat.card V) :
    probability (fun G : SimpleGraph V => ¬VertexConnectedAtLeast G k) ≤
      probability (CommonNeighborFailure (V := V) k) := by
  apply probability_mono
  intro G hG
  by_contra hfail
  exact hG (vertexConnectedAtLeast_of_no_commonNeighborFailure G k hn hfail)

theorem tendsto_probability_not_vertexConnectedAtLeast (k : ℕ) :
    Tendsto (fun n : ℕ => probability (fun G : SimpleGraph (Fin n) =>
      ¬VertexConnectedAtLeast G k)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => probability_nonneg _) _
    (tendsto_probability_commonNeighborFailure k)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact probability_not_vertexConnectedAtLeast_le k (by simpa using hn)

theorem tendsto_probability_not_vertexConnectedAtLeast_fourth (k : ℕ) :
    Tendsto (fun t : ℕ => probability (fun G : SimpleGraph (Fin (t ^ 4)) =>
      ¬VertexConnectedAtLeast G k)) atTop (nhds 0) :=
  (tendsto_probability_not_vertexConnectedAtLeast k).comp
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0))

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

