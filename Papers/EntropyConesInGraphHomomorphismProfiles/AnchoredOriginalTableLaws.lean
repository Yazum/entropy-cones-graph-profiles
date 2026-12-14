import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredOriginalTableChoices
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableMoments

/-! # Unchanged conditional root laws for the original table template -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

set_option maxHeartbeats 1000000

private theorem uniform_fst_composition {Ω Ξ Y : Type*}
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

variable {I V : Type} [Fintype I] [Fintype V]
variable (T : QuasiUniformTable I) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
variable (c₀ : ℕ) (c : I → ℕ) (d : OtherVertex a z hz → ℕ)
variable (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A)

theorem original_anchorRootProbability_typed_eq [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (q : AnchorCopies d (originalOtherAnchors a z hz A))
    (R : Set V) (hRA : Disjoint R A) :
    AnchoredTemplateGluing.anchorRootProbability H A (originalTableGraph T a z hz c₀ c d H)
      (originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q) R =
    TemplateGluing.rootProbability H (originalTableGraph T a z hz c₀ c d H) R := by
  let e := originalAnchorHomEquivFree T a z hz c₀ c d A hzA haA H hH hstar q
  let E := ((splitAnchorChoices T c₀ c d (originalOtherAnchors a z hz A)).symm.trans
    (homEquiv T c₀ c d (relabeledTemplate H a z hz)
      (relabeledTemplate_rigid H hH a z hz) (relabeledTemplate_star H a z hz hstar))).trans
      (homSourceIsoEquiv _ H (originalTableGraph T a z hz c₀ c d H) (templateIso H a z hz))
  let obs := TemplateGluing.rootObservation H (originalTableGraph T a z hz c₀ c d H) R
  let aobs := AnchoredTemplateGluing.anchorRootObservation H A
    (originalTableGraph T a z hz c₀ c d H)
    (originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q) R
  have h₁ := finitePushforward_uniform_comp_equiv e.symm aobs
  have h₂ := finitePushforward_uniform_comp_equiv E obs
  have hfun : obs ∘ E = (aobs ∘ e.symm) ∘ Prod.fst := by
    funext p
    change TemplateGluing.rootObservation H (originalTableGraph T a z hz c₀ c d H) R
      ((homOfChoices T c₀ c d (relabeledTemplate H a z hz)
        ((splitAnchorChoices T c₀ c d (originalOtherAnchors a z hz A)).symm (p.1, p.2))).comp (templateIso H a z hz).symm.toHom) =
      TemplateGluing.rootObservation H (originalTableGraph T a z hz c₀ c d H) R
      ((homOfChoices T c₀ c d (relabeledTemplate H a z hz)
        ((splitAnchorChoices T c₀ c d (originalOtherAnchors a z hz A)).symm (p.1, q))).comp (templateIso H a z hz).symm.toHom)
    exact originalRootObservation_splitChoices T a z hz c₀ c d A hzA haA H R hRA p.1 p.2 q
  rw [hfun, uniform_fst_composition] at h₂
  have hh := h₁.symm.trans h₂
  funext x
  have hhx := congrFun hh x
  simp only [finitePushforward_uniform, finiteFiberCount, Fintype.card_eq_nat_card] at hhx
  unfold AnchoredTemplateGluing.anchorRootProbability TemplateGluing.rootProbability
  simpa only [finitePushforward_uniform, finiteFiberCount, Fintype.card_eq_nat_card] using hhx

theorem original_anchorRootProbability_correct_eq [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (y : A → Vertex T c₀ c d)
    (hy : originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y)
    (R : Set V) (hRA : Disjoint R A) :
    AnchoredTemplateGluing.anchorRootProbability H A (originalTableGraph T a z hz c₀ c d H) y R =
      TemplateGluing.rootProbability H (originalTableGraph T a z hz c₀ c d H) R := by
  obtain ⟨q, rfl⟩ := (originalCorrectAnchorTuple_iff_typed T a z hz c₀ c d A hzA haA y).mp hy
  exact original_anchorRootProbability_typed_eq T a z hz c₀ c d A hzA haA H hH hstar q R hRA

theorem original_anchor_count_pos [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))]
    [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (q : AnchorCopies d (originalOtherAnchors a z hz A)) :
    0 < Nat.card (AnchoredTemplateGluing.AnchorHom H A (originalTableGraph T a z hz c₀ c d H)
      (originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q)) := by
  rw [Nat.card_congr (originalAnchorHomEquivFree T a z hz c₀ c d A hzA haA H hH hstar q)]
  exact Nat.card_pos

theorem original_anchor_count_zero_of_wrong_type (H : SimpleGraph V)
    (hH : EndomorphismRigid H) (y : A → Vertex T c₀ c d)
    (hy : ¬ originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y) :
    Nat.card (AnchoredTemplateGluing.AnchorHom H A (originalTableGraph T a z hz c₀ c d H) y) = 0 := by
  letI := original_anchorHom_isEmpty_of_wrong_type T a z hz c₀ c d A hzA haA H hH y hy
  simp

theorem original_anchorNormalizedMoment_correct_eq [∀ j, Nonempty (Fin (d j))]
    {B : Type} {L : B → Type} [∀ b, Fintype (L b)]
    (H : SimpleGraph V) (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj z (a i))
    (y : A → Vertex T c₀ c d)
    (hy : originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y)
    (S : ∀ b, L b → Set V) (b : B) (hAS : ∀ j, Disjoint A (S b j)) :
    AnchoredTemplateGluing.anchorNormalizedMoment H A S (originalTableGraph T a z hz c₀ c d H) y b =
      TemplateGluing.rootNormalizedMoment H (S b) (originalTableGraph T a z hz c₀ c d H) :=
  anchorNormalizedMoment_eq_of_rootLaws H A S (originalTableGraph T a z hz c₀ c d H) y b
    (fun R hAR => original_anchorRootProbability_correct_eq T a z hz c₀ c d A hzA haA
      H hH hstar y hy R hAR.symm) hAS

#print axioms original_anchorRootProbability_correct_eq
#print axioms original_anchorNormalizedMoment_correct_eq

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


