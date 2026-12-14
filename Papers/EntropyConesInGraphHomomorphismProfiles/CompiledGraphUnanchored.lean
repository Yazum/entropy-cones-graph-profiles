import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledComparisonGraphs
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.RationalComparisonBridge

/-! # Unconditioned block products equal the actual profile monomials -/

open scoped BigOperators
namespace EntropyConesInGraphHomomorphismProfiles

variable {p : ℕ} {V W : Type}

/-- Single roots regarded as groups of size one. -/
def singleRootGrouping (r : Fin p ↪ V) : (Fin p × Fin 1) ↪ V where
  toFun q := r q.1
  inj' _ _ h := Prod.ext (r.injective h) (Subsingleton.elim _ _)

noncomputable section
open scoped Classical
open AnchoredTemplateGluing

variable [Fintype V] [Fintype W] [Nonempty W]

set_option maxHeartbeats 1000000

omit [Fintype V] [Fintype W] [Nonempty W] in
theorem rootGroupSet_singleRootGrouping (r : Fin p ↪ V) (S : Finset (Fin p)) :
    rootGroupSet (singleRootGrouping r) S = singleRootSet r S := by
  ext v
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨i.val, i.property, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(⟨i, hi⟩, 0), h⟩

def rootProfileMoment (H : SimpleGraph V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (a : ProfileIndex (Fin p)) : ℝ :=
  TemplateGluing.rootNormalizedMoment H (profileAttachmentInterfaces r a) G

omit [Nonempty W] in
theorem rootProfileMoment_H (H : SimpleGraph V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) :
    rootProfileMoment H r G (.inl ()) = 1 := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  simp [rootProfileMoment, TemplateGluing.rootNormalizedMoment, ProfileAttachmentIndex,
    finiteExpectation_const _ uniformFiniteWeight_sum]

theorem profileGraph_homDensity_eq_rootProfileMoment (H : SimpleGraph V) (r : Fin p ↪ V)
    (G : SimpleGraph W) (hM : 0 < homCount H G) (a : ProfileIndex (Fin p)) :
    homDensity (profileGraph H (singleRootGrouping r) a) G =
      homDensity H G ^ profileBlockDegree p a * rootProfileMoment H r G a := by
  rcases a with u | (S | j)
  · cases u
    rw [rootProfileMoment_H H r G hM]
    simp [profileGraph, profileBlockDegree]
    rfl
  · change homDensity (TemplateGluing.graph H (fun _ : Unit =>
        rootGroupSet (singleRootGrouping r) S.val)) G = _
    rw [show (fun _ : Unit => rootGroupSet (singleRootGrouping r) S.val) =
      profileAttachmentInterfaces r (.inr (.inl S)) from
      funext fun _ => rootGroupSet_singleRootGrouping r S.val]
    rw [TemplateGluing.homDensity_eq_normalizedMoment H _ G hM]
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.reduceAdd,
      profileBlockDegree]
    rfl
  · change homDensity (TemplateGluing.graph H
        (fun q : NonemptySubset (Fin p) × Fin (j.val + 1) =>
          rootGroupSet (singleRootGrouping r) q.1.val)) G = _
    rw [show (fun q : NonemptySubset (Fin p) × Fin (j.val + 1) =>
      rootGroupSet (singleRootGrouping r) q.1.val) =
      profileAttachmentInterfaces r (.inr (.inr j)) from
      funext fun q => rootGroupSet_singleRootGrouping r q.1.val]
    rw [TemplateGluing.homDensity_eq_normalizedMoment H _ G hM]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      profileBlockDegree, Nat.mul_comm, Nat.add_comm]
    rfl

omit [Nonempty W] in
theorem unconditioned_block_products (H : SimpleGraph V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) (G : SimpleGraph W) (hM : 0 < homCount H G) :
    (∏ b, TemplateGluing.rootNormalizedMoment H
      (withSparesInterfaces (profileBlockInterfaces r n) b) G) =
      RationalMonomial.monomial n (rootProfileMoment H r G) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  have hsp (j : Fin 2) : TemplateGluing.rootNormalizedMoment H
      (withSparesInterfaces (profileBlockInterfaces r n) (.inr j)) G = 1 := by
    simp [TemplateGluing.rootNormalizedMoment, WithSparesIndex,
      finiteExpectation_const _ uniformFiniteWeight_sum]
  rw [Fintype.prod_sum_type]
  simp only [hsp, Finset.prod_const_one, mul_one]
  change (∏ b : ProfileBlock n, rootProfileMoment H r G b.1) = _
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, RationalMonomial.monomial]

theorem profile_monomial_factorization (H : SimpleGraph V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) (G : SimpleGraph W) (hM : 0 < homCount H G) :
    RationalMonomial.monomial (fun a => n a + comparisonSpares p a)
      (fun a => homDensity (profileGraph H (singleRootGrouping r) a) G) =
      homDensity H G ^ ((∑ a, n a * profileBlockDegree p a) + 2) *
        ∏ b, TemplateGluing.rootNormalizedMoment H
          (withSparesInterfaces (profileBlockInterfaces r n) b) G := by
  rw [unconditioned_block_products H r n G hM, RationalMonomial.monomial_add]
  have hsp : RationalMonomial.monomial (comparisonSpares p)
      (fun a => homDensity (profileGraph H (singleRootGrouping r) a) G) =
      homDensity H G ^ 2 := by
    simp [RationalMonomial.monomial, Fintype.prod_sum_type, comparisonSpares, profileGraph]
    rfl
  rw [hsp]
  have hn : RationalMonomial.monomial n
      (fun a => homDensity (profileGraph H (singleRootGrouping r) a) G) =
      homDensity H G ^ (∑ a, n a * profileBlockDegree p a) *
        RationalMonomial.monomial n (rootProfileMoment H r G) := by
    simp only [RationalMonomial.monomial, profileGraph_homDensity_eq_rootProfileMoment H r G hM,
      mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.mul_comm _ _
  rw [hn, pow_add]
  ring

theorem strict_profile_comparison_iff_block_moments (H : SimpleGraph V) (r : Fin p ↪ V)
    (g : NonemptySubset (Fin p) → ℚ) (G : SimpleGraph W) (hM : 0 < homCount H G) :
    (RationalMonomial.monomial (comparisonRight g)
        (fun a => homDensity (profileGraph H (singleRootGrouping r) a) G) <
      RationalMonomial.monomial (comparisonLeft g)
        (fun a => homDensity (profileGraph H (singleRootGrouping r) a) G)) ↔
    (∏ b, TemplateGluing.rootNormalizedMoment H
      (withSparesInterfaces (profileBlockInterfaces r
        (RationalMonomial.rightMultiplicity (comparisonCoefficients g))) b) G) <
    ∏ b, TemplateGluing.rootNormalizedMoment H
      (withSparesInterfaces (profileBlockInterfaces r
        (RationalMonomial.leftMultiplicity (comparisonCoefficients g))) b) G := by
  unfold comparisonRight comparisonLeft
  rw [profile_monomial_factorization H r _ G hM, profile_monomial_factorization H r _ G hM]
  have hbal := RationalMonomial.degree_balance _ _ (comparisonCoefficients_degree_zero g)
  rw [hbal]
  exact mul_lt_mul_iff_right₀ (pow_pos
    ((homDensity_pos_iff H G).mpr ((homCount_pos_iff H G).mp hM)) _)

end
#print axioms profile_monomial_factorization
#print axioms strict_profile_comparison_iff_block_moments
end EntropyConesInGraphHomomorphismProfiles




