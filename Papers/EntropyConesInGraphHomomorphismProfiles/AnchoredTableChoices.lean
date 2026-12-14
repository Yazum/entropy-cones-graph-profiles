import Papers.EntropyConesInGraphHomomorphismProfiles.TableTemplateLabels
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredComparison
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteProducts

/-!
# Actual table-host choices after fixing other-type anchors

The anchor coordinates are a literal factor of the full Hom-choice product.
Wrong-type tuples have no homomorphisms, by rigidity of the template.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type}

def otherAnchorEmbedding (A : Set J) : A ↪ Label I J where
  toFun a := Sum.inr a.val
  inj' _ _ h := Subtype.ext (Sum.inr.inj h)

def otherAnchorSet (A : Set J) : Set (Label I J) := Set.range (otherAnchorEmbedding (I := I) A)

def otherAnchorEquiv (A : Set J) : A ≃ otherAnchorSet (I := I) A :=
  Equiv.ofInjective (otherAnchorEmbedding A) (otherAnchorEmbedding A).injective

variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

abbrev AnchorCopies (A : Set J) := ∀ a : A, Fin (d a.val)

abbrev FreeAnchorChoices (A : Set J) :=
  T.rows × Fin c₀ × (∀ i, Fin (c i)) × (∀ j : ↥(Aᶜ), Fin (d j.val))

def splitAnchorChoices (A : Set J) :
    Choices T c₀ c d ≃ FreeAnchorChoices T c₀ c d A × AnchorCopies d A where
  toFun q := ((q.1, q.2.1, q.2.2.1, fun j => q.2.2.2 j.val),
    fun a => q.2.2.2 a.val)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2.1,
    fun j => if hj : j ∈ A then p.2 ⟨j, hj⟩ else p.1.2.2.2 ⟨j, hj⟩)
  left_inv q := by
    refine Prod.ext (by rfl) ?_
    refine Prod.ext (by rfl) ?_
    refine Prod.ext (by rfl) ?_
    funext j
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · refine Prod.ext (by rfl) ?_
      refine Prod.ext (by rfl) ?_
      refine Prod.ext (by rfl) ?_
      funext j
      exact dif_neg j.property
    · funext a
      exact dif_pos a.property

def typedAnchorTuple (A : Set J) (q : AnchorCopies d A) :
    otherAnchorSet (I := I) A → Vertex T c₀ c d :=
  fun a => Sum.inr (Sum.inr ⟨((otherAnchorEquiv A).symm a).val,
    q ((otherAnchorEquiv A).symm a)⟩)

@[simp] theorem typedAnchorTuple_at (A : Set J) (q : AnchorCopies d A) (a : A) :
    typedAnchorTuple T c₀ c d A q (otherAnchorEquiv A a) =
      Sum.inr (Sum.inr ⟨a.val, q a⟩) := by
  exact congrArg (fun b : A => (Sum.inr (Sum.inr ⟨b.val, q b⟩) : Vertex T c₀ c d))
    ((otherAnchorEquiv (I := I) A).symm_apply_apply a)

def CorrectAnchorTuple (A : Set J) (y : otherAnchorSet (I := I) A → Vertex T c₀ c d) : Prop :=
  ∀ a, label T c₀ c d (y a) = a.val

theorem typedAnchorTuple_correct (A : Set J) (q : AnchorCopies d A) :
    CorrectAnchorTuple T c₀ c d A (typedAnchorTuple T c₀ c d A q) := by
  intro a
  obtain ⟨a, rfl⟩ := (otherAnchorEquiv A).surjective a
  rw [typedAnchorTuple_at]
  rfl

theorem correctAnchorTuple_iff_typed (A : Set J)
    (y : otherAnchorSet (I := I) A → Vertex T c₀ c d) :
    CorrectAnchorTuple T c₀ c d A y ↔ ∃ q : AnchorCopies d A, y = typedAnchorTuple T c₀ c d A q := by
  constructor
  · intro hy
    have hex (a : A) : ∃ q : Fin (d a.val),
        y (otherAnchorEquiv A a) = Sum.inr (Sum.inr ⟨a.val, q⟩) := by
      have h := hy (otherAnchorEquiv A a)
      change label T c₀ c d (y (otherAnchorEquiv A a)) = Sum.inr a.val at h
      cases hv : y (otherAnchorEquiv A a) with
      | inl r => simp [hv, label] at h
      | inr v =>
        cases v with
        | inl v => simp [hv, label] at h
        | inr v =>
          obtain ⟨j, q⟩ := v
          have hj : j = a.val := by simpa [hv, label] using h
          subst j
          exact ⟨q, rfl⟩
    choose q hq using hex
    refine ⟨q, ?_⟩
    funext a
    obtain ⟨a, rfl⟩ := (otherAnchorEquiv A).surjective a
    rw [typedAnchorTuple_at]
    exact hq a
  · rintro ⟨q, rfl⟩
    exact typedAnchorTuple_correct T c₀ c d A q

theorem anchorHom_isEmpty_of_wrong_type (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H) (A : Set J)
    (y : otherAnchorSet (I := I) A → Vertex T c₀ c d)
    (hy : ¬CorrectAnchorTuple T c₀ c d A y) :
    IsEmpty (AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (graph T c₀ c d H) y) :=
  ⟨fun f => hy (fun a => by
    rw [← f.property a]
    exact hom_label T c₀ c d H hH f.val a.val)⟩

theorem hom_fixed_anchors_iff_choices (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A) (f : H →g graph T c₀ c d H) :
    (∀ a : otherAnchorSet A, f a.val = typedAnchorTuple T c₀ c d A q a) ↔
      (splitAnchorChoices T c₀ c d A ((homEquiv T c₀ c d H hH hstar).symm f)).2 = q := by
  let e := homEquiv T c₀ c d H hH hstar
  have hf : homOfChoices T c₀ c d H (e.symm f) = f := e.apply_symm_apply f
  constructor
  · intro h
    funext a
    have ha := h (otherAnchorEquiv A a)
    rw [typedAnchorTuple_at, ← hf] at ha
    change (Sum.inr (Sum.inr ⟨a.val, (e.symm f).2.2.2 a.val⟩) : Vertex T c₀ c d) =
      Sum.inr (Sum.inr ⟨a.val, q a⟩) at ha
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj ha))).2
  · intro h a
    obtain ⟨a, rfl⟩ := (otherAnchorEquiv A).surjective a
    rw [typedAnchorTuple_at, ← hf]
    have ha := congrFun h a
    change (e.symm f).2.2.2 a.val = q a at ha
    change (Sum.inr (Sum.inr ⟨a.val, (e.symm f).2.2.2 a.val⟩) : Vertex T c₀ c d) =
      Sum.inr (Sum.inr ⟨a.val, q a⟩)
    rw [ha]

def productFiberEquiv {Ω Ξ Z : Type*} (e : Ω ≃ Ξ × Z) (z : Z) :
    {x : Ω // (e x).2 = z} ≃ Ξ where
  toFun x := (e x.val).1
  invFun a := ⟨e.symm (a, z), by simp only [Equiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl x.property.symm
  right_inv a := by simp only [Equiv.apply_symm_apply]

/-- Fixing the anchor duplicate coordinates leaves precisely the free choices. -/
def anchorHomEquivFree (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A) :
    AnchoredTemplateGluing.AnchorHom H (otherAnchorSet A) (graph T c₀ c d H)
      (typedAnchorTuple T c₀ c d A q) ≃ FreeAnchorChoices T c₀ c d A :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun f =>
    hom_fixed_anchors_iff_choices T c₀ c d H hH hstar A q f)).trans
      (productFiberEquiv ((homEquiv T c₀ c d H hH hstar).symm.trans
        (splitAnchorChoices T c₀ c d A)) q)

theorem anchorHomEquivFree_symm_apply (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : Set J) (q : AnchorCopies d A) (f : FreeAnchorChoices T c₀ c d A) :
    ((anchorHomEquivFree T c₀ c d H hH hstar A q).symm f).val =
      homOfChoices T c₀ c d H ((splitAnchorChoices T c₀ c d A).symm (f, q)) := rfl

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


