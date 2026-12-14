import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableRelabeling
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableHosts

/-! # Actual anchor fibers for the original, unrelabelled rigid template -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I V : Type}
variable (T : QuasiUniformTable I) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
variable (c₀ : ℕ) (c : I → ℕ) (d : OtherVertex a z hz → ℕ)
variable (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A)

abbrev originalTableGraph (H : SimpleGraph V) :=
  graph T c₀ c d (relabeledTemplate H a z hz)

def originalTypedAnchorTuple
    (q : AnchorCopies d (originalOtherAnchors a z hz A)) :
    A → Vertex T c₀ c d :=
  typedAnchorTuple T c₀ c d (originalOtherAnchors a z hz A) q ∘
    (originalAnchorEquiv a z hz A hzA haA).symm

def originalCorrectAnchorTuple (y : A → Vertex T c₀ c d) : Prop :=
  CorrectAnchorTuple T c₀ c d (originalOtherAnchors a z hz A)
    (y ∘ originalAnchorEquiv a z hz A hzA haA)

theorem originalTypedAnchorTuple_correct
    (q : AnchorCopies d (originalOtherAnchors a z hz A)) :
    originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA
      (originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q) := by
  intro v
  change label T c₀ c d (typedAnchorTuple T c₀ c d _ q
    ((originalAnchorEquiv a z hz A hzA haA).symm
      (originalAnchorEquiv a z hz A hzA haA v))) = v.val
  rw [Equiv.symm_apply_apply]
  exact typedAnchorTuple_correct T c₀ c d _ q v

theorem originalCorrectAnchorTuple_iff_typed (y : A → Vertex T c₀ c d) :
    originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y ↔
      ∃ q : AnchorCopies d (originalOtherAnchors a z hz A),
        y = originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q := by
  constructor
  · intro hy
    obtain ⟨q, hq⟩ := (correctAnchorTuple_iff_typed T c₀ c d _
      (y ∘ originalAnchorEquiv a z hz A hzA haA)).mp hy
    refine ⟨q, ?_⟩
    funext v
    have hv := congrFun hq ((originalAnchorEquiv a z hz A hzA haA).symm v)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, originalTypedAnchorTuple] using hv
  · rintro ⟨q, rfl⟩
    exact originalTypedAnchorTuple_correct T a z hz c₀ c d A hzA haA q

def originalAnchorHomEquiv (H : SimpleGraph V) (y : A → Vertex T c₀ c d) :
    AnchoredTemplateGluing.AnchorHom H A (originalTableGraph T a z hz c₀ c d H) y ≃
    AnchoredTemplateGluing.AnchorHom (relabeledTemplate H a z hz)
      (otherAnchorSet (originalOtherAnchors a z hz A))
      (originalTableGraph T a z hz c₀ c d H)
      (y ∘ originalAnchorEquiv a z hz A hzA haA) where
  toFun f := ⟨f.val.comp (templateIso H a z hz).toHom,
    fun v => f.property (originalAnchorEquiv a z hz A hzA haA v)⟩
  invFun f := ⟨f.val.comp (templateIso H a z hz).symm.toHom, by
    intro v
    have hv := f.property ((originalAnchorEquiv a z hz A hzA haA).symm v)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hv⟩
  left_inv f := by
    apply Subtype.ext
    ext v
    exact congrArg f.val ((templateLabels a z hz).apply_symm_apply v)
  right_inv f := by
    apply Subtype.ext
    ext v
    exact congrArg f.val ((templateLabels a z hz).symm_apply_apply v)

def originalAnchorHomEquivFree (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj z (a i))
    (q : AnchorCopies d (originalOtherAnchors a z hz A)) :
    AnchoredTemplateGluing.AnchorHom H A (originalTableGraph T a z hz c₀ c d H)
      (originalTypedAnchorTuple T a z hz c₀ c d A hzA haA q) ≃
    FreeAnchorChoices T c₀ c d (originalOtherAnchors a z hz A) :=
  (originalAnchorHomEquiv T a z hz c₀ c d A hzA haA H _).trans
    ((Equiv.subtypeEquiv (Equiv.refl _) (fun f => by
      apply forall_congr'
      intro v
      simp only [originalTypedAnchorTuple, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply])).trans (anchorHomEquivFree T c₀ c d (relabeledTemplate H a z hz)
        (relabeledTemplate_rigid H hH a z hz)
        (relabeledTemplate_star H a z hz hstar)
        (originalOtherAnchors a z hz A) q))

theorem original_anchorHom_isEmpty_of_wrong_type (H : SimpleGraph V)
    (hH : EndomorphismRigid H) (y : A → Vertex T c₀ c d)
    (hy : ¬ originalCorrectAnchorTuple T a z hz c₀ c d A hzA haA y) :
    IsEmpty (AnchoredTemplateGluing.AnchorHom H A (originalTableGraph T a z hz c₀ c d H) y) := by
  letI := anchorHom_isEmpty_of_wrong_type T c₀ c d (relabeledTemplate H a z hz)
    (relabeledTemplate_rigid H hH a z hz) (originalOtherAnchors a z hz A)
    (y ∘ originalAnchorEquiv a z hz A hzA haA) hy
  exact ⟨fun f => isEmptyElim (originalAnchorHomEquiv T a z hz c₀ c d A hzA haA H y f)⟩

include hzA haA in
theorem originalRootObservation_splitChoices (H : SimpleGraph V)
    (R : Set V) (hRA : Disjoint R A)
    (f : FreeAnchorChoices T c₀ c d (originalOtherAnchors a z hz A))
    (q q' : AnchorCopies d (originalOtherAnchors a z hz A)) :
    TemplateGluing.rootObservation H (originalTableGraph T a z hz c₀ c d H) R
      ((homOfChoices T c₀ c d (relabeledTemplate H a z hz)
        ((splitAnchorChoices T c₀ c d (originalOtherAnchors a z hz A)).symm (f, q))).comp (templateIso H a z hz).symm.toHom) =
    TemplateGluing.rootObservation H (originalTableGraph T a z hz c₀ c d H) R
      ((homOfChoices T c₀ c d (relabeledTemplate H a z hz)
        ((splitAnchorChoices T c₀ c d (originalOtherAnchors a z hz A)).symm (f, q'))).comp (templateIso H a z hz).symm.toHom) := by
  let R' := (templateLabels a z hz) ⁻¹' R
  have hdis : Disjoint R' (otherAnchorSet (I := I) (originalOtherAnchors a z hz A)) := by
    apply Set.disjoint_left.mpr
    intro v hv ha
    have hAv := (Set.ext_iff.mp (originalAnchor_preimage a z hz A hzA haA) v).mpr ha
    exact Set.disjoint_left.mp hRA hv hAv
  have h := rootObservation_splitChoices T c₀ c d (relabeledTemplate H a z hz)
    (originalOtherAnchors a z hz A) R' hdis f q q'
  funext v
  exact congrFun h ⟨(templateLabels a z hz).symm v.val, by
    simpa only [R', Set.mem_preimage, Equiv.apply_symm_apply] using v.property⟩

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles



