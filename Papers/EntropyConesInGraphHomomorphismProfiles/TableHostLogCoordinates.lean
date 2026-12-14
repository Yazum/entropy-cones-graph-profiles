import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostEncodedMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.DensityTemplateMoments

/-! # Flat common moments and exact logarithmic coordinates of table hosts -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

namespace QuasiUniformTable

variable {I : Type} [Fintype I]

theorem projectionSupport_univ_card (T : QuasiUniformTable I) :
    (T.projectionSupport Finset.univ).card = T.rows.card := by
  letI : DecidableEq (∀ i : (Finset.univ : Finset I), T.alphabet i.1) := Classical.decEq _
  unfold projectionSupport
  apply Finset.card_image_of_injective
  intro x y h
  funext i
  exact congrFun h ⟨i, Finset.mem_univ i⟩

end QuasiUniformTable

namespace TableHost

variable {I J : Type} [Fintype I] [Fintype J]
variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

omit [Fintype I] [Fintype J] in
theorem selectedRootSet_card (A : Finset I) (B : Finset J) :
    Nat.card (selectedRootSet A B) = A.card + B.card := by
  unfold selectedRootSet
  rw [← Nat.card_congr (Equiv.ofInjective (selectedRootLabel A B)
    (selectedRootLabel A B).injective)]
  simp only [RootIndex, Nat.card_sum, Nat.card_eq_finsetCard]

variable [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]

private theorem sum_instances_eq {Ω : Type*} (a b : Fintype Ω) (f : Ω → ℝ) :
    @Finset.sum Ω ℝ _ (@Finset.univ Ω a) f =
      @Finset.sum Ω ℝ _ (@Finset.univ Ω b) f := by
  have hh : a = b := Subsingleton.elim _ _
  subst b
  rfl

theorem rootCollision_eq_inv_support (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    TemplateGluing.rootCollision H (graph T c₀ c d H) (selectedRootSet A B) =
      1 / (Fintype.card (RootSupport T c d A B) : ℝ) := by
  unfold TemplateGluing.rootCollision
  exact (sum_instances_eq _ _ _).trans (rootProbability_collision T c₀ c d H hH hstar A B)
theorem rootFactor_eq_one (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J)
    (f : H →g graph T c₀ c d H) :
    TemplateGluing.rootFactor H (graph T c₀ c d H) (selectedRootSet A B) f = 1 := by
  unfold TemplateGluing.rootFactor
  rw [rootProbability_at_hom T c₀ c d H hH hstar, rootCollision_eq_inv_support T c₀ c d H hH hstar]
  exact div_self (one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Every common moment is exactly one, for any finite family of selected
root sets, including overlapping groups and empty selections. -/
theorem rootCommonMoment_eq_one {K : Type} [Fintype K]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : K → Finset I) (B : K → Finset J) (j : ℕ) :
    TemplateGluing.rootCommonMoment H (graph T c₀ c d H)
      (fun i => selectedRootSet (A i) (B i)) j = 1 := by
  letI : Nonempty (Choices T c₀ c d) := inferInstance
  letI : Nonempty (H →g graph T c₀ c d H) :=
    ⟨homOfChoices T c₀ c d H (Classical.arbitrary _)⟩
  simp only [TemplateGluing.rootCommonMoment, rootFactor_eq_one T c₀ c d H hH hstar,
    Finset.prod_const_one, one_pow, finiteExpectation, mul_one, uniformFiniteWeight_sum]

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem density_rootSecondMoment (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    TemplateGluing.rootSecondMoment H (densityGraph T R H) (selectedRootSet A B) =
      (Fintype.card (Label I J) : ℝ) ^ (A.card + B.card) *
        (∏ i : A, (Fintype.card (T.alphabet i.1) : ℝ)) / (T.projectionSupport A).card := by
  letI : Nonempty (Fin (R / T.rows.card)) :=
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR hrow) (Finset.card_pos.mpr T.rows_nonempty)⟩⟩
  letI : Nonempty (Vertex T (R / T.rows.card)
      (fun i => R / Fintype.card (T.alphabet i)) (fun _ : J => R)) :=
    ⟨Sum.inl (Classical.arbitrary T.rows, Classical.arbitrary _)⟩
  rw [TemplateGluing.rootSecondMoment_eq]
  rw [← Nat.card_eq_fintype_card (α := selectedRootSet A B), selectedRootSet_card]
  have hh := density_rootProbability_normalized_collision T R hR hrow halpha H hH hstar A B
  unfold TemplateGluing.rootCollision
  refine Eq.trans ?_ hh
  exact congrArg (fun x : ℝ => (Fintype.card (Vertex T (R / T.rows.card)
    (fun i => R / Fintype.card (T.alphabet i)) (fun _ : J => R)) : ℝ) ^ (A.card + B.card) * x)
      (sum_instances_eq _ _ _)

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem log_density_rootSecondMoment (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    Real.log (TemplateGluing.rootSecondMoment H (densityGraph T R H) (selectedRootSet A B)) =
      (A.card + B.card : ℕ) * Real.log (Fintype.card (Label I J) : ℝ) +
        (∑ i : A, Real.log (Fintype.card (T.alphabet i.1) : ℝ)) -
          Real.log (T.projectionSupport A).card := by
  rw [density_rootSecondMoment T R hR hrow halpha H hH hstar]
  have hv : (Fintype.card (Label I J) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha (i : A) : (Fintype.card (T.alphabet i.1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (alphabet_card_pos T i.1).ne'
  rw [Real.log_div (mul_ne_zero (pow_ne_zero _ hv) (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)))
    (Nat.cast_ne_zero.mpr (T.projectionSupport_card_pos A).ne'),
    Real.log_mul (pow_ne_zero _ hv) (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)),
    Real.log_pow, Real.log_prod (fun i _ => ha i)]

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem neg_log_count_rootCollision (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    -Real.log (TemplateGluing.rootCollision H (countGraph T H) (selectedRootSet A B)) =
      Real.log (T.projectionSupport A).card := by
  rw [rootCollision_eq_inv_support T 1 (fun _ => 1) (fun _ => 1) H hH hstar,
    rootSupport_card]
  simp only [Finset.prod_const_one, mul_one]
  simp only [one_div, Real.log_inv, neg_neg]

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem neg_log_densityGraph (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    -Real.log (homDensity H (densityGraph T R H)) =
      (Fintype.card (Label I J) : ℝ) * Real.log (Fintype.card (Label I J) : ℝ) +
        ∑ i, Real.log (Fintype.card (T.alphabet i) : ℝ) := by
  rw [homDensity_densityGraph T R hR hrow halpha H hH hstar]
  have hv : (Fintype.card (Label I J) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha (i : I) : (Fintype.card (T.alphabet i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (alphabet_card_pos T i).ne'
  rw [one_div, Real.log_inv, neg_neg,
    Real.log_mul (pow_ne_zero _ hv) (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)),
    Real.log_pow, Real.log_prod (fun i _ => ha i)]

#print axioms rootCommonMoment_eq_one
#print axioms log_density_rootSecondMoment
#print axioms neg_log_densityGraph

end TableHost
end
end EntropyConesInGraphHomomorphismProfiles


