import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableChoices

/-!
# Correct and incorrect anchor tuples in the ordinary table host

The root laws below are proved from the explicit Hom-choice product.
The anchors can be any subset of the other template types, and every
root observation considered is disjoint from those anchors.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

set_option maxHeartbeats 1000000

private theorem uniform_product_fst_pushforward {Ω Ξ Y : Type*}
    [Fintype Ω] [Fintype Ξ] [Nonempty Ξ] (f : Ω → Y) :
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) (f ∘ Prod.fst) =
      finitePushforward (uniformFiniteWeight Ω) f := by
  funext y
  simp only [finitePushforward, Fintype.sum_prod_type, uniformFiniteWeight_prod,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = y
  · simp only [hx, if_true, ← Finset.mul_sum, uniformFiniteWeight_sum, mul_one]
  · simp only [hx, if_false, Finset.sum_const_zero]


variable {I J : Type}
variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

theorem rootObservation_splitChoices (H : SimpleGraph (Label I J))
    (A : Set J) (R : Set (Label I J)) (hRA : Disjoint R (otherAnchorSet A))
    (f : FreeAnchorChoices T c₀ c d A) (q q' : AnchorCopies d A) :
    TemplateGluing.rootObservation H (graph T c₀ c d H) R
      (homOfChoices T c₀ c d H ((splitAnchorChoices T c₀ c d A).symm (f, q))) =
    TemplateGluing.rootObservation H (graph T c₀ c d H) R
      (homOfChoices T c₀ c d H ((splitAnchorChoices T c₀ c d A).symm (f, q'))) := by
  ext v
  obtain ⟨v, hv⟩ := v
  rcases v with (_ | i) | j
  · rfl
  · rfl
  · have hj : j ∉ A := fun h => Set.disjoint_left.mp hRA hv ⟨⟨j, h⟩, rfl⟩
    change (Sum.inr (Sum.inr ⟨j, if h : j ∈ A then q ⟨j, h⟩ else f.2.2.2 ⟨j, h⟩⟩) :
      Vertex T c₀ c d) = Sum.inr (Sum.inr ⟨j, if h : j ∈ A then q' ⟨j, h⟩ else f.2.2.2 ⟨j, h⟩⟩)
    simp only [dif_neg hj]

variable [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem otherAnchorSet_card (A : Set J) :
    Nat.card (otherAnchorSet (I := I) A) = Nat.card A :=
  (Nat.card_congr (otherAnchorEquiv (I := I) A)).symm

omit [Fintype I] [Fintype J] in
theorem anchor_count_mul_copies (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A) :
    Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (graph T c₀ c d H)
      (typedAnchorTuple T c₀ c d A q)) * Nat.card (AnchorCopies d A) =
        homCount H (graph T c₀ c d H) := by
  rw [Nat.card_congr (anchorHomEquivFree T c₀ c d H hH hstar A q), homCount,
    ← Nat.card_congr (homEquiv T c₀ c d H hH hstar),
    Nat.card_congr (splitAnchorChoices T c₀ c d A)]
  exact (Nat.card_prod _ _).symm

theorem anchor_count_pos [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))]
    [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A) :
    0 < Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (graph T c₀ c d H)
      (typedAnchorTuple T c₀ c d A q)) := by
  rw [Nat.card_congr (anchorHomEquivFree T c₀ c d H hH hstar A q)]
  exact Nat.card_pos

/-- Fixing arbitrary correct anchor values leaves every disjoint root law unchanged. -/
theorem anchorRootProbability_typed_eq [Fintype (Vertex T c₀ c d)] [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A)
    (R : Set (Label I J)) (hRA : Disjoint R (otherAnchorSet A)) :
    AnchoredTemplateGluing.anchorRootProbability H (otherAnchorSet A) (graph T c₀ c d H)
      (typedAnchorTuple T c₀ c d A q) R =
        TemplateGluing.rootProbability H (graph T c₀ c d H) R := by
  let e := anchorHomEquivFree T c₀ c d H hH hstar A q
  let E := ((splitAnchorChoices T c₀ c d A).symm.trans (homEquiv T c₀ c d H hH hstar))
  let obs := TemplateGluing.rootObservation H (graph T c₀ c d H) R
  let aobs := AnchoredTemplateGluing.anchorRootObservation H (otherAnchorSet A)
    (graph T c₀ c d H) (typedAnchorTuple T c₀ c d A q) R
  have h₁ := finitePushforward_uniform_comp_equiv e.symm aobs
  have h₂ := finitePushforward_uniform_comp_equiv E obs
  have hfun : obs ∘ E = (aobs ∘ e.symm) ∘ Prod.fst := by
    funext p
    change TemplateGluing.rootObservation H (graph T c₀ c d H) R
      (homOfChoices T c₀ c d H ((splitAnchorChoices T c₀ c d A).symm (p.1, p.2))) =
      TemplateGluing.rootObservation H (graph T c₀ c d H) R
        (homOfChoices T c₀ c d H ((splitAnchorChoices T c₀ c d A).symm (p.1, q)))
    exact rootObservation_splitChoices T c₀ c d H A R hRA p.1 p.2 q
  rw [hfun, uniform_product_fst_pushforward] at h₂
  have hh := h₁.symm.trans h₂
  funext x
  have hhx := congrFun hh x
  simp only [finitePushforward_uniform, finiteFiberCount, Fintype.card_eq_nat_card] at hhx
  unfold AnchoredTemplateGluing.anchorRootProbability TemplateGluing.rootProbability
  simpa only [finitePushforward_uniform, finiteFiberCount, Fintype.card_eq_nat_card] using hhx

theorem anchorRootProbability_correct_eq [Fintype (Vertex T c₀ c d)] [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (y : otherAnchorSet (I := I) A → Vertex T c₀ c d)
    (hy : CorrectAnchorTuple T c₀ c d A y)
    (R : Set (Label I J)) (hRA : Disjoint R (otherAnchorSet A)) :
    AnchoredTemplateGluing.anchorRootProbability H (otherAnchorSet A) (graph T c₀ c d H) y R =
      TemplateGluing.rootProbability H (graph T c₀ c d H) R := by
  obtain ⟨q, rfl⟩ := (correctAnchorTuple_iff_typed T c₀ c d A y).mp hy
  exact anchorRootProbability_typed_eq T c₀ c d H hH hstar A q R hRA

omit [Fintype I] [Fintype J] in
theorem exists_correct_anchor_tuple [∀ j, Nonempty (Fin (d j))] (A : Set J) :
    ∃ y : otherAnchorSet (I := I) A → Vertex T c₀ c d,
      CorrectAnchorTuple T c₀ c d A y :=
  ⟨typedAnchorTuple T c₀ c d A (Classical.arbitrary _),
    typedAnchorTuple_correct T c₀ c d A _⟩

theorem anchor_count_eq_zero_of_wrong_type (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H) (A : Set J)
    (y : otherAnchorSet (I := I) A → Vertex T c₀ c d)
    (hy : ¬CorrectAnchorTuple T c₀ c d A y) :
    Nat.card (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (graph T c₀ c d H) y) = 0 := by
  letI := anchorHom_isEmpty_of_wrong_type T c₀ c d H hH A y hy
  simp

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles









