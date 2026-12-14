import Papers.EntropyConesInGraphHomomorphismProfiles.NormalizedTemplateMoments

/-! # Uniform root references and vertex normalization

These identities convert the ordinary-count formulas to probability densities.
The reference law is the uniform law on all root assignments in the finite host.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

theorem relativeSecondMoment_uniform {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    relativeSecondMoment p (uniformFiniteWeight Ω) =
      (Fintype.card Ω : ℝ) * ∑ x, p x ^ 2 := by
  change (∑ x, p x ^ 2 / (1 / (Fintype.card Ω : ℝ))) =
    (Fintype.card Ω : ℝ) * ∑ x, p x ^ 2
  simp only [div_eq_mul_inv, one_mul, inv_inv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

namespace TemplateGluing

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]

def rootSecondMoment (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V) : ℝ :=
  relativeSecondMoment (rootProbability H G S) (uniformFiniteWeight (S → W))

theorem rootSecondMoment_eq (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    [Nonempty W] :
    rootSecondMoment H G S = (Fintype.card W : ℝ) ^ Fintype.card S * rootCollision H G S := by
  rw [rootSecondMoment, relativeSecondMoment_uniform]
  simp only [Fintype.card_fun, Nat.cast_pow, rootCollision]

theorem card_vertex_add_roots (S : I → Set V) :
    Fintype.card (Vertex S) + ∑ i, Fintype.card (S i) =
      (Fintype.card I + 1) * Fintype.card V := by
  rw [card_vertex, add_assoc, ← Finset.sum_add_distrib]
  have hsplit (i : I) :
      Fintype.card {v : V // v ∉ S i} + Fintype.card (S i) = Fintype.card V := by
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  simp_rw [hsplit]
  simp [Nat.add_mul, Nat.add_comm]

theorem host_normalization_identity (S : I → Set V) (n : ℝ) :
    n ^ Fintype.card (Vertex S) * ∏ i, n ^ Fintype.card (S i) =
      (n ^ Fintype.card V) ^ (Fintype.card I + 1) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, card_vertex_add_roots]
  rw [Nat.mul_comm, pow_mul]

theorem homDensity_eq_root_moment (H : SimpleGraph V) (S : I → Set V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) :
    homDensity (graph H S) G =
      homDensity H G ^ (Fintype.card I + 1) *
        (∏ i, (Fintype.card W : ℝ) ^ Fintype.card (S i)) *
        finiteExpectation (uniformFiniteWeight (H →g G))
          (fun f => ∏ i, rootProbability H G (S i) (rootObservation H G (S i) f)) := by
  have hn : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm := host_normalization_identity S (Fintype.card W : ℝ)
  simp only [homDensity, Nat.card_eq_fintype_card, homCount_eq_root_moment H S G hM]
  rw [div_pow]
  field_simp
  rw [← hnorm]
  ring

theorem homDensity_doubleGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    [Nonempty W] (hM : 0 < homCount H G) :
    homDensity (doubleGraph H S) G = homDensity H G ^ 2 * rootSecondMoment H G S := by
  have h := homDensity_eq_root_moment H (fun _ : Unit => S) G hM
  simp only [Fintype.card_unit, Nat.reduceAdd, Finset.prod_const, Finset.card_univ,
    pow_one] at h
  rw [rootProbability_expectation] at h
  change homDensity (graph H (fun _ : Unit => S)) G = _
  rw [h, rootSecondMoment_eq]
  ring

end TemplateGluing
end

#print axioms TemplateGluing.homDensity_doubleGraph
#print axioms TemplateGluing.card_vertex_add_roots

end EntropyConesInGraphHomomorphismProfiles

