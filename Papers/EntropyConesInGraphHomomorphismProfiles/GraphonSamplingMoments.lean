import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonSamplingJoint
import Papers.EntropyConesInGraphHomomorphismProfiles.InjectiveHomDensity

/-! # The exact first moment and second-moment bound for injective counts -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonMomentEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U V : Type*} [Fintype U] [Fintype V]

def injectiveCount (H : SimpleGraph U) (b : Bits V) : ℝ := ∑ f : U ↪ V, homIndicator H f b

theorem mean_injectiveCount (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W) (injectiveCount (V := V) H) =
      (Fintype.card (U ↪ V) : ℝ) * W.homDensity H := by
  unfold injectiveCount
  rw [finiteExpectation_sum]
  have hm (f : U ↪ V) : finiteExpectation (weight W) (homIndicator H f) = W.homDensity H :=
    injective_hom_probability W H f
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem joint_probability_le_one (W : Graphon) (H : SimpleGraph U) (f g : U ↪ V) :
    finiteExpectation (weight W) (fun b => homIndicator H f b * homIndicator H g b) ≤ 1 := by
  calc
    _ ≤ finiteExpectation (weight W) (fun _ : Bits V => 1) := by
      apply finiteExpectation_mono (weight_nonneg W)
      intro b
      calc
        _ ≤ 1 * homIndicator H g b :=
          mul_le_mul_of_nonneg_right (homIndicator_le_one H f b) (homIndicator_nonneg H g b)
        _ ≤ 1 := by simpa only [one_mul] using homIndicator_le_one H g b
    _ = 1 := finiteExpectation_const _ (weight_sum W) 1

set_option maxHeartbeats 800000 in
/-- All pairs with disjoint vertex images have the exact product expectation;
all other pairs contribute at most one. -/
theorem secondMoment_injectiveCount_le (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W) (fun b : Bits V => injectiveCount H b ^ 2) ≤
      (Fintype.card (U ⊕ U ↪ V) : ℝ) * W.homDensity H ^ 2 +
        ((Fintype.card (U ↪ V) : ℝ) ^ 2 - Fintype.card (U ⊕ U ↪ V)) := by
  let P := (U ↪ V) × (U ↪ V)
  let good (p : P) := Disjoint (Set.range p.1) (Set.range p.2)
  let M (p : P) := finiteExpectation (weight W)
    (fun b => homIndicator H p.1 b * homIndicator H p.2 b)
  have hexpand : finiteExpectation (weight W) (fun b : Bits V => injectiveCount H b ^ 2) =
      ∑ p : P, M p := by
    have hp (b : Bits V) : injectiveCount H b ^ 2 =
        ∑ p : P, homIndicator H p.1 b * homIndicator H p.2 b := by
      change (∑ f : U ↪ V, homIndicator H f b) ^ 2 =
        ∑ p : (U ↪ V) × (U ↪ V), homIndicator H p.1 b * homIndicator H p.2 b
      rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
    simp_rw [hp]
    exact finiteExpectation_sum (Ω := Bits V) (I := P) (weight W)
      (fun (p : P) (b : Bits V) => homIndicator H p.1 b * homIndicator H p.2 b)
  have hpoint (p : P) : M p ≤ if good p then W.homDensity H ^ 2 else 1 := by
    by_cases hp : good p
    · simp only [hp, if_true]
      exact (disjoint_hom_joint_probability W H H p.1 p.2 hp).le.trans_eq (pow_two _).symm
    · simp only [hp, if_false]
      exact joint_probability_le_one W H p.1 p.2
  have hbound := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hpoint p)
  have hs : (∑ p : P, if good p then W.homDensity H ^ 2 else 1) =
      (Fintype.card {p : P // good p} : ℝ) * W.homDensity H ^ 2 +
        Fintype.card {p : P // ¬good p} := by
    rw [← Fintype.sum_subtype_add_sum_subtype good
      (fun p => if good p then W.homDensity H ^ 2 else 1)]
    have hy (p : {p : P // good p}) : (if good p.val then W.homDensity H ^ 2 else 1) =
        W.homDensity H ^ 2 := if_pos p.property
    have hn (p : {p : P // ¬good p}) : (if good p.val then W.homDensity H ^ 2 else 1) = 1 :=
      if_neg p.property
    simp only [hy, hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard := Fintype.sum_subtype_add_sum_subtype good (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcard
  have hgood : Fintype.card {p : P // good p} = Fintype.card (U ⊕ U ↪ V) :=
    (Fintype.card_congr (Equiv.sumEmbeddingEquivProdEmbeddingDisjoint (α := U) (β := U) (γ := V))).symm
  have hP : (Fintype.card P : ℝ) = (Fintype.card (U ↪ V) : ℝ) ^ 2 := by
    simp only [P, Fintype.card_prod, Nat.cast_mul, pow_two]
  rw [hs, hgood] at hbound
  rw [hgood, hP] at hcard
  rw [hexpand]
  linarith

private theorem expectation_div_const {Ω : Type*} [Fintype Ω]
    (w a : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => a x / c) = finiteExpectation w a / c := by
  simp only [finiteExpectation, mul_div_assoc, Finset.sum_div]

theorem mean_injectiveHomDensity (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W) (fun b : Bits V => injectiveHomDensity H (graph b)) =
      embeddingFraction U V * W.homDensity H := by
  change finiteExpectation (weight W)
    (fun b : Bits V => injectiveCount H b / (Fintype.card V : ℝ) ^ Fintype.card U) = _
  rw [expectation_div_const, mean_injectiveCount]
  unfold embeddingFraction
  ring

theorem secondMoment_injectiveHomDensity_le (W : Graphon) (H : SimpleGraph U) :
    finiteExpectation (weight W) (fun b : Bits V => injectiveHomDensity H (graph b) ^ 2) ≤
      embeddingFraction (U ⊕ U) V * W.homDensity H ^ 2 +
        (embeddingFraction U V ^ 2 - embeddingFraction (U ⊕ U) V) := by
  change finiteExpectation (weight W)
    (fun b : Bits V => (injectiveCount H b / (Fintype.card V : ℝ) ^ Fintype.card U) ^ 2) ≤ _
  simp_rw [div_pow]
  rw [expectation_div_const]
  have hh := div_le_div_of_nonneg_right (secondMoment_injectiveCount_le (V := V) W H)
    (sq_nonneg ((Fintype.card V : ℝ) ^ Fintype.card U))
  refine hh.trans_eq ?_
  simp only [embeddingFraction, Fintype.card_sum, pow_add, pow_two, div_mul_eq_div_mul_one_div,
    add_div, sub_div, mul_div_assoc]
  ring

#print axioms mean_injectiveHomDensity
#print axioms secondMoment_injectiveHomDensity_le

end

end GraphonSampling
end EntropyConesInGraphHomomorphismProfiles




