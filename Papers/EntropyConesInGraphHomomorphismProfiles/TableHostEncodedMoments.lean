import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostRootLaws
import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostSizes
import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateMoments

/-! # Exact encoded second moments of the ordinary table hosts -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable (T : QuasiUniformTable I)

/-- The literal selected root set in the template. -/
def selectedRootSet (A : Finset I) (B : Finset J) : Set (Label I J) :=
  Set.range (selectedRootLabel A B)

def selectedRootValuesEquiv {W : Type} (A : Finset I) (B : Finset J) :
    (selectedRootSet A B → W) ≃ (RootIndex A B → W) where
  toFun f i := f ⟨selectedRootLabel A B i, ⟨i, rfl⟩⟩
  invFun f v := f ((Equiv.ofInjective (selectedRootLabel A B)
    (selectedRootLabel A B).injective).symm v)
  left_inv f := by
    funext v
    exact congrArg f ((Equiv.ofInjective (selectedRootLabel A B)
      (selectedRootLabel A B).injective).apply_symm_apply v)
  right_inv f := by
    funext i
    exact congrArg f ((Equiv.ofInjective (selectedRootLabel A B)
      (selectedRootLabel A B).injective).symm_apply_apply i)

private theorem uniformPushforward_comp_instances {Ω Ξ Z : Type*}
    (a a' : Fintype Ω) (b : Fintype Ξ) (c : Fintype Z) (X : Ω → Ξ) (Y : Ξ → Z) :
    @finitePushforward Ω Z a (@uniformFiniteWeight Ω a) (Y ∘ X) =
      @finitePushforward Ξ Z b (@finitePushforward Ω Ξ a' (@uniformFiniteWeight Ω a') X) Y := by
  have ha : a = a' := Subsingleton.elim _ _
  subst a'
  exact (@finitePushforward_comp Ω Ξ a b Z c (@uniformFiniteWeight Ω a) X Y).symm
variable (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

theorem rootLaw_eq_pushforward_rootProbability (H : SimpleGraph (Label I J))
    (A : Finset I) (B : Finset J) :
    rootLaw T c₀ c d H A B =
      finitePushforward (TemplateGluing.rootProbability H (graph T c₀ c d H)
        (selectedRootSet A B)) (selectedRootValuesEquiv A B) := by
  unfold rootLaw TemplateGluing.rootProbability
  exact uniformPushforward_comp_instances _ _ _ inferInstance
    (TemplateGluing.rootObservation H (graph T c₀ c d H) (selectedRootSet A B))
    (selectedRootValuesEquiv A B)

omit [Fintype I] [Fintype J] in
theorem rootSupport_card (A : Finset I) (B : Finset J) :
    Fintype.card (RootSupport T c d A B) =
      (T.projectionSupport A).card * (∏ i : A, c i.1) * ∏ j : B, d j.1 := by
  simp only [RootSupport, Fintype.card_prod, Fintype.card_coe, Fintype.card_pi,
    Fintype.card_fin, mul_assoc]

variable [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]

theorem rootProbability_collision (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    (∑ y, (TemplateGluing.rootProbability H (graph T c₀ c d H) (selectedRootSet A B) y)^2) =
      1 / (Fintype.card (RootSupport T c d A B) : ℝ) := by
  have hh := rootLaw_collision T c₀ c d H hH hstar A B
  rw [rootLaw_eq_pushforward_rootProbability, finitePushforward_sq_sum_injective _
    (selectedRootValuesEquiv A B).injective] at hh
  exact hh

theorem rootProbability_at_hom (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J)
    (f : H →g graph T c₀ c d H) :
    TemplateGluing.rootProbability H (graph T c₀ c d H) (selectedRootSet A B)
      (TemplateGluing.rootObservation H (graph T c₀ c d H) (selectedRootSet A B) f) =
        1 / (Fintype.card (RootSupport T c d A B) : ℝ) := by
  have hh := rootLaw_at_hom T c₀ c d H hH hstar A B f
  rw [rootLaw_eq_pushforward_rootProbability] at hh
  change finitePushforward _ (selectedRootValuesEquiv A B)
    ((selectedRootValuesEquiv A B) (TemplateGluing.rootObservation H
      (graph T c₀ c d H) (selectedRootSet A B) f)) = _ at hh
  rw [finitePushforward_injective_at _ (selectedRootValuesEquiv A B).injective] at hh
  exact hh

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem count_rootProbability_collision (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    (∑ y, (TemplateGluing.rootProbability H (countGraph T H) (selectedRootSet A B) y)^2) =
      1 / ((T.projectionSupport A).card : ℝ) := by
  have hh := rootProbability_collision T 1 (fun _ => 1) (fun _ => 1) H hH hstar A B
  simpa only [rootSupport_card, Finset.prod_const_one, mul_one] using hh

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
theorem count_rootProbability_at_hom (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J)
    (f : H →g countGraph T H) :
    TemplateGluing.rootProbability H (countGraph T H) (selectedRootSet A B)
      (TemplateGluing.rootObservation H (countGraph T H) (selectedRootSet A B) f) =
        1 / ((T.projectionSupport A).card : ℝ) := by
  have hh := rootProbability_at_hom T 1 (fun _ => 1) (fun _ => 1) H hH hstar A B f
  simpa only [rootSupport_card, Finset.prod_const_one, mul_one] using hh

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] [Fintype I] [Fintype J] in
/-- The integer cancellation behind all encoded normalized marginal moments. -/
theorem density_rootSupport_card_mul (R : ℕ)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R) (A : Finset I) (B : Finset J) :
    Fintype.card (RootSupport T (fun i => R / Fintype.card (T.alphabet i))
      (fun _ : J => R) A B) * (∏ i : A, Fintype.card (T.alphabet i.1)) =
        (T.projectionSupport A).card * R ^ (A.card + B.card) := by
  rw [rootSupport_card]
  have hc : (∏ i : A, R / Fintype.card (T.alphabet i.1)) *
      (∏ i : A, Fintype.card (T.alphabet i.1)) = R ^ A.card := by
    rw [← Finset.prod_mul_distrib]
    simp only [Nat.div_mul_cancel (halpha _), Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc
    _ = (T.projectionSupport A).card *
        ((∏ i : A, R / Fintype.card (T.alphabet i.1)) *
          (∏ i : A, Fintype.card (T.alphabet i.1))) * R ^ B.card := by ring
    _ = _ := by rw [hc, pow_add]; ring

omit [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))] in
/-- Equation (encoded-density) for every selected collection of roots, with
its actual uniform host product reference. -/
theorem density_rootProbability_normalized_collision (R : ℕ) (hR : 0 < R)
    (hrow : T.rows.card ∣ R) (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    (Fintype.card (Vertex T (R / T.rows.card)
      (fun i => R / Fintype.card (T.alphabet i)) (fun _ : J => R)) : ℝ) ^ (A.card + B.card) *
        (∑ y, (TemplateGluing.rootProbability H (densityGraph T R H) (selectedRootSet A B) y)^2) =
      (Fintype.card (Label I J) : ℝ) ^ (A.card + B.card) *
        (∏ i : A, (Fintype.card (T.alphabet i.1) : ℝ)) / (T.projectionSupport A).card := by
  letI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  letI : Nonempty (Fin (R / T.rows.card)) :=
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR hrow) (Finset.card_pos.mpr T.rows_nonempty)⟩⟩
  letI (i : I) : Nonempty (Fin (R / Fintype.card (T.alphabet i))) :=
    ⟨⟨0, Nat.div_pos (Nat.le_of_dvd hR (halpha i)) (alphabet_card_pos T i)⟩⟩
  rw [rootProbability_collision T _ _ _ H hH hstar, densityHost_card T R hrow halpha,
    Nat.cast_mul, mul_pow]
  have hs : ((T.projectionSupport A).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (T.projectionSupport_card_pos A).ne'
  have hp : (Fintype.card (RootSupport T (fun i => R / Fintype.card (T.alphabet i))
      (fun _ : J => R) A B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card (RootSupport T (fun i => R / Fintype.card (T.alphabet i))
      (fun _ : J => R) A B) : ℝ) * (∏ i : A, (Fintype.card (T.alphabet i.1) : ℝ)) =
        (T.projectionSupport A).card * (R : ℝ) ^ (A.card + B.card) := by
    exact_mod_cast density_rootSupport_card_mul T R halpha A B
  field_simp
  nlinarith [congrArg (fun x : ℝ => (Fintype.card (Label I J) : ℝ) ^ (A.card + B.card) * x) hh]

#print axioms count_rootProbability_collision
#print axioms density_rootProbability_normalized_collision

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles





