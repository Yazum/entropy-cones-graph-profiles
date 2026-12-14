import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableMass
import Papers.EntropyConesInGraphHomomorphismProfiles.DensityTemplateMoments

/-! # Unconditional and anchored normalized moments in actual table hosts -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

set_option maxHeartbeats 1000000

namespace TemplateGluing

variable {V W D : Type*} [Fintype V] [Fintype W] [Fintype D]

/-- The density moment relative to uniform root assignments in the ordinary host. -/
def rootNormalizedMoment (H : SimpleGraph V) (S : D → Set V) (G : SimpleGraph W) : ℝ :=
  finiteExpectation (uniformFiniteWeight (H →g G))
    (fun f => ∏ j, (Nat.card W : ℝ) ^ Nat.card (S j) *
      rootProbability H G (S j) (rootObservation H G (S j) f))

theorem homDensity_eq_normalizedMoment (H : SimpleGraph V) (S : D → Set V)
    (G : SimpleGraph W) [Nonempty W] (hM : 0 < homCount H G) :
    homDensity (graph H S) G =
      homDensity H G ^ (Nat.card D + 1) * rootNormalizedMoment H S G := by
  rw [homDensity_eq_root_moment H S G hM]
  simp only [rootNormalizedMoment, Finset.prod_mul_distrib, finiteExpectation_const_mul,
    Nat.card_eq_fintype_card, mul_assoc]

end TemplateGluing

/-- Equality of the genuine root laws preserves every test expectation. -/
theorem anchorExpectation_eq_of_rootLaw_eq {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (A : Set V) (G : SimpleGraph W) (y : A → W) (R : Set V)
    (hlaw : AnchoredTemplateGluing.anchorRootProbability H A G y R =
      TemplateGluing.rootProbability H G R) (f : (R → W) → ℝ) :
    finiteExpectation (uniformFiniteWeight (AnchoredTemplateGluing.AnchorHom H A G y))
      (fun h => f (AnchoredTemplateGluing.anchorRootObservation H A G y R h)) =
    finiteExpectation (uniformFiniteWeight (H →g G))
      (fun h => f (TemplateGluing.rootObservation H G R h)) := by
  unfold finiteExpectation
  calc
    _ = ∑ x, AnchoredTemplateGluing.anchorRootProbability H A G y R x * f x :=
      (finitePushforward_expectation _ _ f).symm
    _ = ∑ x, TemplateGluing.rootProbability H G R x * f x := by rw [hlaw]
    _ = _ := finitePushforward_expectation _ _ f


/-- Joint root-law invariance implies every normalized block moment is unchanged. -/
theorem anchorNormalizedMoment_eq_of_rootLaws {V W B : Type*} {L : B → Type*}
    [Fintype V] [Fintype W] [∀ b, Fintype (L b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, L b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B)
    (hlaw : ∀ R, Disjoint A R → AnchoredTemplateGluing.anchorRootProbability H A G y R =
      TemplateGluing.rootProbability H G R)
    (hAS : ∀ j, Disjoint A (S b j)) :
    AnchoredTemplateGluing.anchorNormalizedMoment H A S G y b =
      TemplateGluing.rootNormalizedMoment H (S b) G := by
  let R := Aᶜ
  have hsub (j : L b) (v : S b j) : v.val ∈ R :=
    fun hv => Set.disjoint_left.mp (hAS j) hv v.property
  let f : (R → W) → ℝ := fun x =>
    ∏ j, (Nat.card W : ℝ) ^ Nat.card (S b j) *
      TemplateGluing.rootProbability H G (S b j) (fun v => x ⟨v.val, hsub j v⟩)
  have h := anchorExpectation_eq_of_rootLaw_eq H A G y R (hlaw R disjoint_compl_right) f
  unfold AnchoredTemplateGluing.anchorNormalizedMoment AnchoredTemplateGluing.anchorMarginalDensity
  simp_rw [hlaw _ (hAS _)]
  exact h


namespace TableHost

variable {I J : Type} [Fintype I] [Fintype J]
variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

theorem anchorNormalizedMoment_correct_eq [∀ j, Nonempty (Fin (d j))]
    {B : Type} {L : B → Type} [∀ b, Fintype (L b)]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (y : otherAnchorSet (I := I) A → Vertex T c₀ c d)
    (hy : CorrectAnchorTuple T c₀ c d A y)
    (S : ∀ b, L b → Set (Label I J)) (b : B)
    (hAS : ∀ j, Disjoint (otherAnchorSet A) (S b j)) :
    AnchoredTemplateGluing.anchorNormalizedMoment H (otherAnchorSet A) S (graph T c₀ c d H) y b =
      TemplateGluing.rootNormalizedMoment H (S b) (graph T c₀ c d H) := by
  exact anchorNormalizedMoment_eq_of_rootLaws H (otherAnchorSet A) S (graph T c₀ c d H) y b
    (fun R hAR => anchorRootProbability_correct_eq T c₀ c d H hH hstar A y hy R hAR.symm) hAS

/-- A strict unconditioned comparison is strict on every positive anchor fiber.
Wrong-type anchor tuples contribute zero on both sides. -/
theorem homDensity_lt_of_rootNormalizedMoments_lt
    [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]
    {B C : Type} {L : B → Type} {M : C → Type}
    [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    [∀ b, Fintype (L b)] [∀ c, Fintype (M c)]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (S : ∀ b, L b → Set (Label I J)) (U : ∀ c, M c → Set (Label I J))
    (hAS : ∀ b j, Disjoint (otherAnchorSet A) (S b j))
    (hAU : ∀ c j, Disjoint (otherAnchorSet A) (U c j))
    (hcopies : (∑ b, (Nat.card (L b) + 1)) = ∑ c, (Nat.card (M c) + 1))
    (hlt : (∏ b, TemplateGluing.rootNormalizedMoment H (S b) (graph T c₀ c d H)) <
      ∏ cidx, TemplateGluing.rootNormalizedMoment H (U cidx) (graph T c₀ c d H)) :
    homDensity (AnchoredTemplateGluing.graph H (otherAnchorSet A) S) (graph T c₀ c d H) <
      homDensity (AnchoredTemplateGluing.graph H (otherAnchorSet A) U) (graph T c₀ c d H) := by
  letI : Nonempty (Vertex T c₀ c d) := ⟨Sum.inl (Classical.arbitrary _, Classical.arbitrary _)⟩
  apply AnchoredTemplateGluing.homDensity_lt_of_anchor_normalizedMoments_le_of_exists_lt
    H (otherAnchorSet A) S U (graph T c₀ c d H) hAS hAU hcopies
  · intro y hM
    have hy : CorrectAnchorTuple T c₀ c d A y := by
      by_contra hn
      have hz := anchor_count_eq_zero_of_wrong_type T c₀ c d H hH A y hn
      omega
    simp_rw [anchorNormalizedMoment_correct_eq T c₀ c d H hH hstar A y hy S _ (hAS _),
      anchorNormalizedMoment_correct_eq T c₀ c d H hH hstar A y hy U _ (hAU _)]
    exact hlt.le
  · let q : AnchorCopies d A := Classical.arbitrary _
    let y := typedAnchorTuple T c₀ c d A q
    have hy := typedAnchorTuple_correct T c₀ c d A q
    refine ⟨y, anchor_count_pos T c₀ c d H hH hstar A q, ?_⟩
    simp_rw [anchorNormalizedMoment_correct_eq T c₀ c d H hH hstar A y hy S _ (hAS _),
      anchorNormalizedMoment_correct_eq T c₀ c d H hH hstar A y hy U _ (hAU _)]
    exact hlt

#print axioms homDensity_lt_of_rootNormalizedMoments_lt

end TableHost
end
end EntropyConesInGraphHomomorphismProfiles





