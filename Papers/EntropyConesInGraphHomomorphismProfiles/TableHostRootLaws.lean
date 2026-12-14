import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostRealizations
import Papers.EntropyConesInGraphHomomorphismProfiles.TableProjectionLaws
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteProducts

/-!
# Actual rooted homomorphism laws of table hosts

The selected roots consist of active types A and other types B. Their joint
law is exactly uniform on the table projection times the independent copy
choices. The observation reads the actual vertex values of graph homomorphisms.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

abbrev RootIndex (A : Finset I) (B : Finset J) := A ⊕ B

abbrev RootSupport (A : Finset I) (B : Finset J) :=
  (T.projectionSupport A) × (∀ i : A, Fin (c i.1)) × (∀ j : B, Fin (d j.1))

/-- The actual labels of the selected roots. -/
def selectedRootLabel (A : Finset I) (B : Finset J) : RootIndex A B ↪ Label I J where
  toFun
    | Sum.inl i => Sum.inl (some i.1)
    | Sum.inr j => Sum.inr j.1
  inj' := by
    intro x y h
    rcases x with i | j <;> rcases y with k | l
    · exact congrArg Sum.inl (Subtype.ext (Option.some.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

def rootObservation (H : SimpleGraph (Label I J)) (A : Finset I) (B : Finset J)
    (f : H →g graph T c₀ c d H) : RootIndex A B → Vertex T c₀ c d :=
  fun i => f (selectedRootLabel A B i)

def copyProjection (A : Finset I) (B : Finset J) :
    (Fin c₀ × (∀ i, Fin (c i)) × (∀ j, Fin (d j))) →
      (∀ i : A, Fin (c i.1)) × (∀ j : B, Fin (d j.1)) :=
  Prod.map (projectTuple A) (projectTuple B) ∘ Prod.snd

def choiceProjection (A : Finset I) (B : Finset J) :
    Choices T c₀ c d → RootSupport T c d A B :=
  Prod.map (T.rowProjection A) (copyProjection c₀ c d A B)

def supportEmbedding (A : Finset I) (B : Finset J) :
    RootSupport T c d A B ↪ (RootIndex A B → Vertex T c₀ c d) where
  toFun s
    | Sum.inl i => Sum.inr (Sum.inl ⟨i.1, (s.1.1 i, s.2.1 i)⟩)
    | Sum.inr j => Sum.inr (Sum.inr ⟨j.1, s.2.2 j⟩)
  inj' := by
    intro s t h
    have hi (i : A) : (s.1.1 i, s.2.1 i) = (t.1.1 i, t.2.1 i) := by
      have hh := congrFun h (Sum.inl i)
      change (Sum.inr (Sum.inl ⟨i.1, (s.1.1 i, s.2.1 i)⟩) : Vertex T c₀ c d) =
        Sum.inr (Sum.inl ⟨i.1, (t.1.1 i, t.2.1 i)⟩) at hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hh))).2
    have hrow : s.1 = t.1 := Subtype.ext (funext fun i =>
      congrArg (fun z : T.alphabet i.1 × Fin (c i.1) => z.1) (hi i))
    have hcopy : s.2.1 = t.2.1 := funext fun i =>
      congrArg (fun z : T.alphabet i.1 × Fin (c i.1) => z.2) (hi i)
    have hj : s.2.2 = t.2.2 := by
      funext j
      have hh := congrFun h (Sum.inr j)
      change (Sum.inr (Sum.inr ⟨j.1, s.2.2 j⟩) : Vertex T c₀ c d) =
        Sum.inr (Sum.inr ⟨j.1, t.2.2 j⟩) at hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hh))).2
    exact Prod.ext hrow (Prod.ext hcopy hj)

omit [Fintype I] [Fintype J] in
@[simp] theorem rootObservation_homOfChoices (H : SimpleGraph (Label I J))
    (A : Finset I) (B : Finset J) (q : Choices T c₀ c d) :
    rootObservation T c₀ c d H A B (homOfChoices T c₀ c d H q) =
      supportEmbedding T c₀ c d A B (choiceProjection T c₀ c d A B q) := by
  funext i
  cases i <;> rfl

variable [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]

theorem copyProjection_uniform (A : Finset I) (B : Finset J) :
    finitePushforward
      (uniformFiniteWeight (Fin c₀ × (∀ i, Fin (c i)) × (∀ j, Fin (d j))))
      (copyProjection c₀ c d A B) =
        uniformFiniteWeight ((∀ i : A, Fin (c i.1)) × (∀ j : B, Fin (d j.1))) := by
  unfold copyProjection
  rw [← finitePushforward_comp, finitePushforward_uniform_snd,
    finitePushforward_uniform_prod_map]
  have hA := finitePushforward_uniform_restrict (β := fun i => Fin (c i)) (fun i => i ∈ A)
  have hB := finitePushforward_uniform_restrict (β := fun j => Fin (d j)) (fun j => j ∈ B)
  change finitePushforward _ (projectTuple A) = _ at hA
  change finitePushforward _ (projectTuple B) = _ at hB
  rw [hA, hB]
  funext z
  simpa only [uniformFiniteWeight, ← Nat.card_eq_fintype_card] using
    (uniformFiniteWeight_prod z.1 z.2).symm

theorem choiceProjection_uniform (A : Finset I) (B : Finset J) :
    finitePushforward (uniformFiniteWeight (Choices T c₀ c d))
      (choiceProjection T c₀ c d A B) = uniformFiniteWeight (RootSupport T c d A B) := by
  unfold choiceProjection
  rw [finitePushforward_uniform_prod_map, T.rowProjection_uniform,
    copyProjection_uniform c₀ c d A B]
  funext z
  simpa only [uniformFiniteWeight, ← Nat.card_eq_fintype_card] using
    (uniformFiniteWeight_prod z.1 z.2).symm

/-- The genuine uniform homomorphism law, read at the selected actual roots. -/
def rootLaw (H : SimpleGraph (Label I J)) (A : Finset I) (B : Finset J) :
    (RootIndex A B → Vertex T c₀ c d) → ℝ :=
  finitePushforward (uniformFiniteWeight (H →g graph T c₀ c d H))
    (rootObservation T c₀ c d H A B)

theorem rootLaw_eq_uniform_support (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    rootLaw T c₀ c d H A B =
      finitePushforward (uniformFiniteWeight (RootSupport T c d A B))
        (supportEmbedding T c₀ c d A B) := by
  unfold rootLaw
  rw [← finitePushforward_uniform_comp_equiv (homEquiv T c₀ c d H hH hstar)]
  have he : (rootObservation T c₀ c d H A B) ∘ (homEquiv T c₀ c d H hH hstar) =
      (supportEmbedding T c₀ c d A B) ∘ (choiceProjection T c₀ c d A B) := by
    funext q
    exact rootObservation_homOfChoices T c₀ c d H A B q
  rw [he, ← finitePushforward_comp, choiceProjection_uniform]

theorem rootLaw_collision (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    (∑ y, (rootLaw T c₀ c d H A B y) ^ 2) =
      1 / (Fintype.card (RootSupport T c d A B) : ℝ) := by
  rw [rootLaw_eq_uniform_support T c₀ c d H hH hstar,
    finitePushforward_sq_sum_injective _ (supportEmbedding T c₀ c d A B).injective,
    uniformFiniteWeight_sq_sum]

theorem rootLaw_at_hom (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J)
    (f : H →g graph T c₀ c d H) :
    rootLaw T c₀ c d H A B (rootObservation T c₀ c d H A B f) =
      1 / (Fintype.card (RootSupport T c d A B) : ℝ) := by
  obtain ⟨q, rfl⟩ := (homEquiv T c₀ c d H hH hstar).surjective f
  rw [rootLaw_eq_uniform_support T c₀ c d H hH hstar]
  change finitePushforward _ _ (rootObservation T c₀ c d H A B
    (homOfChoices T c₀ c d H q)) = _
  rw [rootObservation_homOfChoices, finitePushforward_injective_at _
    (supportEmbedding T c₀ c d A B).injective]
  rfl

#print axioms rootLaw_eq_uniform_support
#print axioms rootLaw_collision

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles

