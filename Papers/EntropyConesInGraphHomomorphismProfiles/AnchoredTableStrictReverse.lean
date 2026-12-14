import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredOriginalTableLaws

/-! # Strict reverse comparisons in genuine equal-size table hosts

The source template and anchors are the original vertices. The canonical
labeling is used only in the proved Hom equivalences. Both graphs are
ordinary finite simple graphs, and incorrect anchor tuples contribute zero.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V]
variable (T : QuasiUniformTable I) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
variable (c₀ : ℕ) (c : I → ℕ) (d : OtherVertex a z hz → ℕ)
variable (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A)

include hzA haA

theorem originalTableGraph_strict_of_moments
    [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]
    {B C : Type} {L : B → Type} {M : C → Type}
    [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    [∀ b, Fintype (L b)] [∀ cidx, Fintype (M cidx)]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (S : ∀ b, L b → Set V) (U : ∀ cidx, M cidx → Set V)
    (hAS : ∀ b j, Disjoint A (S b j)) (hAU : ∀ cidx j, Disjoint A (U cidx j))
    (hcopies : (∑ b, (Nat.card (L b) + 1)) = ∑ cidx, (Nat.card (M cidx) + 1))
    (hlt : (∏ b, TemplateGluing.rootNormalizedMoment H (S b) (originalTableGraph T a z hz c₀ c d H)) <
      ∏ cidx, TemplateGluing.rootNormalizedMoment H (U cidx) (originalTableGraph T a z hz c₀ c d H)) :
    homDensity (AnchoredTemplateGluing.graph H A S) (originalTableGraph T a z hz c₀ c d H) <
      homDensity (AnchoredTemplateGluing.graph H A U) (originalTableGraph T a z hz c₀ c d H) := by
  letI : Nonempty (Vertex T c₀ c d) := ⟨Sum.inl (Classical.arbitrary _, Classical.arbitrary _)⟩
  apply AnchoredTemplateGluing.homDensity_lt_of_anchor_normalizedMoments_le_of_exists_lt
    H A S U (originalTableGraph T a z hz c₀ c d H) hAS hAU hcopies
  · intro y hM
    have hy : originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y := by
      by_contra hn
      have he := original_anchor_count_zero_of_wrong_type T a z hz c₀ c d A hzA haA H hH y hn
      omega
    simp_rw [original_anchorNormalizedMoment_correct_eq T a z hz c₀ c d A hzA haA
      H hH hstar y hy S _ (hAS _),
      original_anchorNormalizedMoment_correct_eq T a z hz c₀ c d A hzA haA
        H hH hstar y hy U _ (hAU _)]
    exact hlt.le
  · let q : AnchorCopies d (originalOtherAnchors a z hz A) := Classical.arbitrary _
    let y := originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q
    have hy := originalTypedAnchorTuple_correct T a z hz c₀ c d A hzA haA q
    refine ⟨y, original_anchor_count_pos T a z hz c₀ c d A hzA haA H hH hstar q, ?_⟩
    simp_rw [original_anchorNormalizedMoment_correct_eq T a z hz c₀ c d A hzA haA
      H hH hstar y hy S _ (hAS _),
      original_anchorNormalizedMoment_correct_eq T a z hz c₀ c d A hzA haA
        H hH hstar y hy U _ (hAU _)]
    exact hlt

/-- The exact finite host used in the source transfers every strict block
moment inequality to the actual anchored pair. -/
theorem originalDensityHost_strict_of_moments
    (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    {B C : Type} {L : B → Type} {M : C → Type}
    [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    [∀ b, Fintype (L b)] [∀ cidx, Fintype (M cidx)]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (S : ∀ b, L b → Set V) (U : ∀ cidx, M cidx → Set V)
    (hAS : ∀ b j, Disjoint A (S b j)) (hAU : ∀ cidx j, Disjoint A (U cidx j))
    (hcopies : (∑ b, (Nat.card (L b) + 1)) = ∑ cidx, (Nat.card (M cidx) + 1))
    (hlt : (∏ b, TemplateGluing.rootNormalizedMoment H (S b) (originalDensityHost T R H a z hz)) <
      ∏ cidx, TemplateGluing.rootNormalizedMoment H (U cidx) (originalDensityHost T R H a z hz)) :
    homDensity (AnchoredTemplateGluing.graph H A S) (originalDensityHost T R H a z hz) <
      homDensity (AnchoredTemplateGluing.graph H A U) (originalDensityHost T R H a z hz) := by
  letI : Nonempty (Fin (R / T.rows.card)) :=
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR hrow) (Finset.card_pos.mpr T.rows_nonempty)⟩⟩
  letI : ∀ i, Nonempty (Fin (R / Fintype.card (T.alphabet i))) := fun i =>
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR (halpha i)) (alphabet_card_pos T i)⟩⟩
  letI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  exact originalTableGraph_strict_of_moments T a z hz (R / T.rows.card)
    (fun i => R / Fintype.card (T.alphabet i)) (fun _ => R) A hzA haA
    H hH hstar S U hAS hAU hcopies hlt

theorem originalDensityHost_anchorMass
    (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (y : A → Vertex T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
      (fun _ : OtherVertex a z hz => R))
    (hy : originalCorrectAnchorTuple T a z hz (R / T.rows.card)
      (fun i => R / Fintype.card (T.alphabet i)) (fun _ => R) A hzA haA y) :
    AnchoredTemplateGluing.anchorMass H A (originalDensityHost T R H a z hz) y =
      (Nat.card V : ℝ) ^ Nat.card A * homDensity H (originalDensityHost T R H a z hz) := by
  let A' := otherAnchorSet (I := I) (originalOtherAnchors a z hz A)
  let y' := y ∘ originalAnchorEquiv a z hz A hzA haA
  let e : ↥(A'ᶜ) ≃ ↥(Aᶜ) :=
    Equiv.subtypeEquiv (templateLabels a z hz) (fun v =>
      not_congr (Set.ext_iff.mp (originalAnchor_preimage a z hz A hzA haA) v).symm)
  have hc : Nat.card ↥(A'ᶜ) = Nat.card ↥(Aᶜ) := Nat.card_congr e
  calc
    _ = AnchoredTemplateGluing.anchorMass (relabeledTemplate H a z hz) A'
        (originalDensityHost T R H a z hz) y' := by
      unfold AnchoredTemplateGluing.anchorMass
      rw [Nat.card_congr (originalAnchorHomEquiv T a z hz (R / T.rows.card)
        (fun i => R / Fintype.card (T.alphabet i)) (fun _ => R) A hzA haA H y), hc]
    _ = (Nat.card (Label I (OtherVertex a z hz)) : ℝ) ^ Nat.card (originalOtherAnchors a z hz A) *
        homDensity (relabeledTemplate H a z hz) (originalDensityHost T R H a z hz) :=
      density_anchorMass_correct T R hR hrow halpha _ (relabeledTemplate_rigid H hH a z hz)
        (relabeledTemplate_star H a z hz hstar) (originalOtherAnchors a z hz A) y' hy
    _ = _ := by
      rw [Nat.card_congr (templateLabels a z hz), originalOtherAnchors_card a z hz A hzA haA,
        homDensity_source_iso _ H _ (templateIso H a z hz)]

#print axioms originalDensityHost_strict_of_moments
#print axioms originalDensityHost_anchorMass

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


