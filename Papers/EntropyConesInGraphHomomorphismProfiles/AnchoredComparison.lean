import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredRootKernel

/-! # Integrating finite anchor-fiber comparisons, including strict witnesses -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V W B C : Type*} {J : B → Type*} {L : C → Type*}
variable [Fintype V] [Fintype W] [Nonempty W] [Fintype B] [Fintype C]
variable [∀ b, Fintype (J b)] [∀ c, Fintype (L c)]

theorem homDensity_le_of_anchor_products_le
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) (T : ∀ c, L c → Set V)
    (G : SimpleGraph W)
    (hcmp : ∀ y : A → W, (∏ b, blockConditionalDensity H A S G y b) ≤
      ∏ c, blockConditionalDensity H A T G y c) :
    homDensity (graph H A S) G ≤ homDensity (graph H A T) G := by
  rw [homDensity_eq_anchor_average_prod, homDensity_eq_anchor_average_prod]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hcmp y) (by positivity)

theorem homDensity_lt_of_anchor_products_le_of_exists_lt
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) (T : ∀ c, L c → Set V)
    (G : SimpleGraph W)
    (hcmp : ∀ y : A → W, (∏ b, blockConditionalDensity H A S G y b) ≤
      ∏ c, blockConditionalDensity H A T G y c)
    (hstrict : ∃ y : A → W, (∏ b, blockConditionalDensity H A S G y b) <
      ∏ c, blockConditionalDensity H A T G y c) :
    homDensity (graph H A S) G < homDensity (graph H A T) G := by
  rw [homDensity_eq_anchor_average_prod, homDensity_eq_anchor_average_prod]
  apply mul_lt_mul_of_pos_left
  · obtain ⟨y, hy⟩ := hstrict
    exact Finset.sum_lt_sum (fun x _ => hcmp x) ⟨y, Finset.mem_univ y, hy⟩
  · exact one_div_pos.mpr (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)

/-- One positive anchor tuple with a strict moment inequality suffices for a
strict comparison of the two actual finite graph densities. -/
theorem homDensity_lt_of_anchor_normalizedMoments_le_of_exists_lt
    [Nonempty B] [Nonempty C]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) (T : ∀ c, L c → Set V)
    (G : SimpleGraph W)
    (hAS : ∀ b j, Disjoint A (S b j)) (hAT : ∀ c j, Disjoint A (T c j))
    (hcopies : (∑ b, (Nat.card (J b) + 1)) = ∑ c, (Nat.card (L c) + 1))
    (hcmp : ∀ y : A → W, 0 < Nat.card (AnchorHom H A G y) →
      (∏ b, anchorNormalizedMoment H A S G y b) ≤ ∏ c, anchorNormalizedMoment H A T G y c)
    (hstrict : ∃ y : A → W, 0 < Nat.card (AnchorHom H A G y) ∧
      (∏ b, anchorNormalizedMoment H A S G y b) < ∏ c, anchorNormalizedMoment H A T G y c) :
    homDensity (graph H A S) G < homDensity (graph H A T) G := by
  apply homDensity_lt_of_anchor_products_le_of_exists_lt H A S T G
  · intro y
    by_cases hM : Nat.card (AnchorHom H A G y) = 0
    · rw [product_blockConditionalDensity_eq_zero_of_anchor_zero H A S G y hM,
        product_blockConditionalDensity_eq_zero_of_anchor_zero H A T G y hM]
    · have hpos := Nat.pos_of_ne_zero hM
      rw [product_blockConditionalDensity_eq_mass_pow H A S G y hAS hpos,
        product_blockConditionalDensity_eq_mass_pow H A T G y hAT hpos, hcopies]
      exact mul_le_mul_of_nonneg_left (hcmp y hpos) (pow_nonneg (anchorMass_nonneg H A G y) _)
  · obtain ⟨y, hM, hlt⟩ := hstrict
    refine ⟨y, ?_⟩
    rw [product_blockConditionalDensity_eq_mass_pow H A S G y hAS hM,
      product_blockConditionalDensity_eq_mass_pow H A T G y hAT hM, hcopies]
    exact mul_lt_mul_of_pos_left hlt (pow_pos (anchorMass_pos H A G y hM) _)

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

