import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableHosts

/-! # Exact anchor masses in equal-type-size ordinary table hosts -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] (T : QuasiUniformTable I)

omit [Fintype I] in
theorem density_anchor_count_mul (R : ℕ) (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies (fun _ : J => R) A) :
    Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (densityGraph T R H)
      (typedAnchorTuple T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
        (fun _ => R) A q)) * R ^ Nat.card A = homCount H (densityGraph T R H) := by
  simpa only [AnchorCopies, Nat.card_fun, Nat.card_fin] using
    anchor_count_mul_copies T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
      (fun _ => R) H hH hstar A q

theorem density_anchor_count_pos (R : ℕ) (hR : 0 < R)
    (hrow : T.rows.card ∣ R) (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies (fun _ : J => R) A) :
    0 < Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (densityGraph T R H)
      (typedAnchorTuple T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
        (fun _ => R) A q)) := by
  letI : Nonempty (Fin (R / T.rows.card)) :=
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR hrow) (Finset.card_pos.mpr T.rows_nonempty)⟩⟩
  letI : ∀ i, Nonempty (Fin (R / Fintype.card (T.alphabet i))) := fun i =>
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR (halpha i)) (alphabet_card_pos T i)⟩⟩
  letI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  exact anchor_count_pos T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
    (fun _ : J => R) H hH hstar A q

/-- The source's anchor normalization is exactly v(H)^|A| times t(H,G). -/
theorem density_anchorMass (R : ℕ) (hR : 0 < R)
    (hrow : T.rows.card ∣ R) (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies (fun _ : J => R) A) :
    AnchoredTemplateGluing.anchorMass H (otherAnchorSet A) (densityGraph T R H)
      (typedAnchorTuple T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
        (fun _ => R) A q) =
      (Nat.card (Label I J) : ℝ) ^ Nat.card A * homDensity H (densityGraph T R H) := by
  let W := Vertex T (R / T.rows.card)
    (fun i => R / Fintype.card (T.alphabet i)) (fun _ : J => R)
  have hv : (Nat.card (Label I J) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [Nat.card_eq_fintype_card, label_card]
    omega
  have hr : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hn : (Nat.card W : ℝ) = (Nat.card (Label I J) : ℝ) * R := by
    have hnNat : Nat.card W = Nat.card (Label I J) * R := by
      simpa only [Nat.card_eq_fintype_card] using densityHost_card (J := J) T R hrow halpha
    exact_mod_cast hnNat
  have hn0 : (Nat.card W : ℝ) ≠ 0 := by rw [hn]; exact mul_ne_zero hv hr
  have hsplit : Nat.card (Label I J) = Nat.card (otherAnchorSet (I := I) A) +
      Nat.card ↥((otherAnchorSet (I := I) A)ᶜ) := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.Set.sumCompl (otherAnchorSet (I := I) A))).symm
  have hnorm : (Nat.card W : ℝ) ^ Nat.card (Label I J) =
      ((Nat.card (Label I J) : ℝ) ^ Nat.card A * (R : ℝ) ^ Nat.card A) *
        (Nat.card W : ℝ) ^ Nat.card ↥((otherAnchorSet (I := I) A)ᶜ) := by
    calc
      _ = (Nat.card W : ℝ) ^ Nat.card (otherAnchorSet (I := I) A) *
          (Nat.card W : ℝ) ^ Nat.card ↥((otherAnchorSet (I := I) A)ᶜ) := by
            rw [← pow_add, ← hsplit]
      _ = _ := by rw [otherAnchorSet_card, hn, mul_pow]
  have hcount : (homCount H (densityGraph T R H) : ℝ) =
      (Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (densityGraph T R H)
        (typedAnchorTuple T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i))
          (fun _ => R) A q)) : ℝ) * (R : ℝ) ^ Nat.card A := by
    exact_mod_cast (density_anchor_count_mul T R H hH hstar A q).symm
  unfold AnchoredTemplateGluing.anchorMass homDensity
  change _ / (Nat.card W : ℝ) ^ _ = _ * (_ / (Nat.card W : ℝ) ^ _)
  rw [hcount, hnorm]
  field_simp

theorem density_anchorMass_correct (R : ℕ) (hR : 0 < R)
    (hrow : T.rows.card ∣ R) (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J)
    (y : otherAnchorSet (I := I) A →
      Vertex T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i)) (fun _ => R))
    (hy : CorrectAnchorTuple T _ _ _ A y) :
    AnchoredTemplateGluing.anchorMass H (otherAnchorSet A) (densityGraph T R H) y =
      (Nat.card (Label I J) : ℝ) ^ Nat.card A * homDensity H (densityGraph T R H) := by
  obtain ⟨q, rfl⟩ := (correctAnchorTuple_iff_typed T _ _ _ A y).mp hy
  exact density_anchorMass T R hR hrow halpha H hH hstar A q

#print axioms density_anchorMass

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


