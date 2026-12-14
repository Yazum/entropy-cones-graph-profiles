import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateMoments

/-! # Common normalized root moments and the raw T_j identity -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TemplateGluing

noncomputable section

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]

def rootCollision (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V) : ℝ :=
  ∑ y, (rootProbability H G S y) ^ 2

def rootFactor (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V) (f : H →g G) : ℝ :=
  rootProbability H G S (rootObservation H G S f) / rootCollision H G S

theorem rootProbability_nonneg (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (y : S → W) : 0 ≤ rootProbability H G S y :=
  finitePushforward_nonneg (by intro x; unfold uniformFiniteWeight; positivity) _ _

theorem rootCollision_pos (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) : 0 < rootCollision H G S := by
  simpa only [relativeSecondMoment, div_one, rootCollision] using
    relativeSecondMoment_pos (rootProbability_nonneg H G S) (rootProbability_sum H G S hM)
      (r := fun _ => (1 : ℝ)) (fun _ => zero_lt_one)

theorem rootProbability_expectation (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V) :
    finiteExpectation (uniformFiniteWeight (H →g G))
      (fun f => rootProbability H G S (rootObservation H G S f)) = rootCollision H G S := by
  symm
  simpa only [finiteExpectation, rootCollision, pow_two] using
    finitePushforward_expectation (uniformFiniteWeight (H →g G)) (rootObservation H G S)
      (rootProbability H G S)

theorem rootFactor_pos (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) (f : H →g G) : 0 < rootFactor H G S f :=
  div_pos (rootProbability_at_pos H G S hM f) (rootCollision_pos H G S hM)

theorem rootFactor_expectation (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) :
    finiteExpectation (uniformFiniteWeight (H →g G)) (rootFactor H G S) = 1 := by
  unfold rootFactor
  simp only [finiteExpectation, ← mul_div_assoc, ← Finset.sum_div]
  change finiteExpectation (uniformFiniteWeight (H →g G))
    (fun f => rootProbability H G S (rootObservation H G S f)) / rootCollision H G S = 1
  rw [rootProbability_expectation, div_self (rootCollision_pos H G S hM).ne']

theorem rootCollision_mul_factor (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) (f : H →g G) :
    rootCollision H G S * rootFactor H G S f =
      rootProbability H G S (rootObservation H G S f) := by
  unfold rootFactor
  exact mul_div_cancel₀ _ (rootCollision_pos H G S hM).ne'

def momentGraph (H : SimpleGraph V) (S : I → Set V) (j : ℕ) :
    SimpleGraph (Vertex (fun q : I × Fin j => S q.1)) :=
  graph H (fun q : I × Fin j => S q.1)

def rootCommonMoment (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V) (j : ℕ) : ℝ :=
  finiteExpectation (uniformFiniteWeight (H →g G)) (fun f => (∏ i, rootFactor H G (S i) f) ^ j)

theorem repeated_root_product (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    (hM : 0 < homCount H G) (j : ℕ) (f : H →g G) :
    (∏ q : I × Fin j, rootProbability H G (S q.1) (rootObservation H G (S q.1) f)) =
      (∏ i, (rootCollision H G (S i)) ^ j) * (∏ i, rootFactor H G (S i) f) ^ j := by
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [← rootCollision_mul_factor H G _ hM f, mul_pow]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_pow]

/-- Equation (rawT) for every natural j, including its empty-attachment case. -/
theorem homCount_momentGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : I → Set V)
    (hM : 0 < homCount H G) (j : ℕ) :
    (homCount (momentGraph H S j) G : ℝ) =
      (homCount H G : ℝ) ^ (1 + j * Fintype.card I) *
        (∏ i, rootCollision H G (S i) ^ j) * rootCommonMoment H G S j := by
  unfold momentGraph
  rw [homCount_eq_root_moment H _ G hM]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hprod : (fun f : H →g G =>
      ∏ q : I × Fin j, rootProbability H G (S q.1) (rootObservation H G (S q.1) f)) =
      fun f => (∏ i, rootCollision H G (S i) ^ j) * (∏ i, rootFactor H G (S i) f) ^ j :=
    funext (repeated_root_product H G S hM j)
  rw [hprod, finiteExpectation_const_mul]
  have he : Fintype.card I * j + 1 = 1 + j * Fintype.card I := by rw [Nat.mul_comm, Nat.add_comm]
  rw [he]
  exact (mul_assoc _ _ _).symm

end
end TemplateGluing

#print axioms TemplateGluing.rootFactor_expectation
#print axioms TemplateGluing.homCount_momentGraph

end EntropyConesInGraphHomomorphismProfiles

