import Papers.EntropyConesInGraphHomomorphismProfiles.RationalComparisonCompiler
import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateTransferStructure
import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileTemplateExistence

/-! # Actual anchored graphs compiled from the rational multiplicities -/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {p : ℕ} {V : Type}

/-- The literal attached-copy indices of H, D_A, T_1 and T_2. -/
def ProfileAttachmentIndex (p : ℕ) : ProfileIndex (Fin p) → Type
  | .inl _ => PEmpty
  | .inr (.inl _) => Unit
  | .inr (.inr j) => NonemptySubset (Fin p) × Fin (j.val + 1)

instance profileAttachmentIndex_fintype (a : ProfileIndex (Fin p)) :
    Fintype (ProfileAttachmentIndex p a) := by
  rcases a with u | (A | j) <;> dsimp [ProfileAttachmentIndex] <;> infer_instance

/-- A root subset, with its finite existential membership test. -/
def singleRootSet (r : Fin p ↪ V) (A : Finset (Fin p)) : Set V :=
  {v | ∃ i, i ∈ A ∧ r i = v}

instance singleRootSet_decidable [DecidableEq V] (r : Fin p ↪ V)
    (A : Finset (Fin p)) : DecidablePred (singleRootSet r A) :=
  fun _ => inferInstanceAs (Decidable (∃ i, i ∈ A ∧ r i = _))

def profileAttachmentInterfaces (r : Fin p ↪ V) :
    ∀ a, ProfileAttachmentIndex p a → Set V
  | .inl _, j => PEmpty.elim j
  | .inr (.inl A), _ => singleRootSet r A.val
  | .inr (.inr _), q => singleRootSet r q.1.val

/-- A distinct actual block for each occurrence in the monomial. -/
abbrev ProfileBlock (n : ProfileIndex (Fin p) → ℕ) := Σ a, Fin (n a)

def profileBlockInterfaces (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) :
    ∀ b : ProfileBlock n, ProfileAttachmentIndex p b.1 → Set V :=
  fun b => profileAttachmentInterfaces r b.1

abbrev CompiledVertex (A : Set V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) :=
  AnchoredTemplateGluing.Vertex A
    (AnchoredTemplateGluing.withSparesInterfaces (profileBlockInterfaces r n))

noncomputable def compiledGraph (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) : SimpleGraph (CompiledVertex A r n) :=
  AnchoredTemplateGluing.withSparesGraph H A (profileBlockInterfaces r n)

noncomputable abbrev compiledLeftGraph (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (g : NonemptySubset (Fin p) → ℚ) :=
  compiledGraph H A r (RationalMonomial.leftMultiplicity (comparisonCoefficients g))

noncomputable abbrev compiledRightGraph (H : SimpleGraph V) (A : Set V) (r : Fin p ↪ V)
    (g : NonemptySubset (Fin p) → ℚ) :=
  compiledGraph H A r (RationalMonomial.rightMultiplicity (comparisonCoefficients g))

section Proofs
open scoped Classical

theorem profileAttachmentIndex_card (a : ProfileIndex (Fin p)) :
    Nat.card (ProfileAttachmentIndex p a) + 1 = profileBlockDegree p a := by
  rcases a with u | (A | j)
  · simp [ProfileAttachmentIndex, profileBlockDegree]
  · simp [ProfileAttachmentIndex, profileBlockDegree]
  · simp [ProfileAttachmentIndex, profileBlockDegree, Nat.card_eq_fintype_card,
      Nat.mul_comm, Nat.add_comm]

theorem profileBlock_copy_sum (n : ProfileIndex (Fin p) → ℕ) :
    (∑ b : ProfileBlock n, (Nat.card (ProfileAttachmentIndex p b.1) + 1)) =
      ∑ a, n a * profileBlockDegree p a := by
  simp only [Fintype.sum_sigma, profileAttachmentIndex_card, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

theorem compiled_raw_copy_balance (g : NonemptySubset (Fin p) → ℚ) :
    (∑ b : ProfileBlock (RationalMonomial.leftMultiplicity (comparisonCoefficients g)),
      (Nat.card (ProfileAttachmentIndex p b.1) + 1)) =
    ∑ b : ProfileBlock (RationalMonomial.rightMultiplicity (comparisonCoefficients g)),
      (Nat.card (ProfileAttachmentIndex p b.1) + 1) := by
  rw [profileBlock_copy_sum, profileBlock_copy_sum]
  exact RationalMonomial.degree_balance _ _ (comparisonCoefficients_degree_zero g)

theorem singleRootSet_subset_range (r : Fin p ↪ V) (A : Finset (Fin p)) :
    singleRootSet r A ⊆ Set.range r := by
  rintro v ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

theorem profileAttachmentInterfaces_subset (r : Fin p ↪ V)
    (a : ProfileIndex (Fin p)) (j : ProfileAttachmentIndex p a) :
    profileAttachmentInterfaces r a j ⊆ Set.range r := by
  rcases a with u | (A | q)
  · exact j.elim
  · exact singleRootSet_subset_range r A.val
  · exact singleRootSet_subset_range r j.1.val

theorem profileBlockInterfaces_independent (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ)
    (h : H.IsIndepSet (Set.range r ∪ A)) :
    ∀ b j, H.IsIndepSet (A ∪ profileBlockInterfaces r n b j) := by
  intro b j
  apply h.mono
  intro v hv
  exact hv.elim Or.inr (fun hv => Or.inl (profileAttachmentInterfaces_subset r b.1 j hv))

theorem profileBlockInterfaces_disjoint (A : Set V) (r : Fin p ↪ V)
    (n : ProfileIndex (Fin p) → ℕ) (h : Disjoint (Set.range r) A) :
    ∀ b j, Disjoint A (profileBlockInterfaces r n b j) := by
  intro b j
  exact h.symm.mono_right (profileAttachmentInterfaces_subset r b.1 j)

theorem compiledGraph_edgeSet_ncard (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ)
    (h : H.IsIndepSet (Set.range r ∪ A)) :
    (compiledGraph H A r n).edgeSet.ncard =
      ((∑ a, n a * profileBlockDegree p a) + 2) * H.edgeSet.ncard := by
  rw [compiledGraph, AnchoredTemplateGluing.withSpares_edgeSet_ncard H A _
    (h.mono Set.subset_union_right) (profileBlockInterfaces_independent H A r n h),
    profileBlock_copy_sum]

theorem compiled_equal_positive_edges (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ)
    (h : H.IsIndepSet (Set.range r ∪ A)) (he : 0 < H.edgeSet.ncard) :
    (compiledLeftGraph H A r g).edgeSet.ncard =
      (compiledRightGraph H A r g).edgeSet.ncard ∧
    0 < (compiledLeftGraph H A r g).edgeSet.ncard :=
  AnchoredTemplateGluing.withSpares_equal_positive_edges H A _ _
    (h.mono Set.subset_union_right)
    (profileBlockInterfaces_independent H A r _ h)
    (profileBlockInterfaces_independent H A r _ h) (compiled_raw_copy_balance g) he

theorem profileBlockDegree_le (hp : 0 < p) (a : ProfileIndex (Fin p)) :
    profileBlockDegree p a ≤ 1 + 2 * Fintype.card (NonemptySubset (Fin p)) := by
  have hm : 0 < Fintype.card (NonemptySubset (Fin p)) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨{⟨0, hp⟩}, Finset.singleton_nonempty _⟩⟩
  rcases a with u | (A | j)
  · simp [profileBlockDegree]
  · dsimp [profileBlockDegree]; omega
  · dsimp [profileBlockDegree]
    have hj := j.isLt
    have hm' := Nat.mul_le_mul_right (Fintype.card (NonemptySubset (Fin p)))
      (show j.val + 1 ≤ 2 by omega)
    omega

variable [Fintype V]

theorem compiledGraph_connectivity (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ)
    (k : ℕ) (hH : VertexConnectedAtLeast H k) (hA : A.ncard = k)
    (z : V) (hz : z ∉ A) : VertexConnectivityExactly (compiledGraph H A r n) k :=
  AnchoredTemplateGluing.withSpares_vertexConnectivityExactly H A _ k hH hA z hz

noncomputable def compiledGraph_coreRetract (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) (hH : EndomorphismRigid H) :
    CoreRetract H (compiledGraph H A r n) :=
  AnchoredTemplateGluing.withSpares_coreRetract H A _ hH

theorem compiledGraph_cut_components (H : SimpleGraph V) (A : Set V)
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) (hp : 0 < p) :
    ∃ cut : Finset (CompiledVertex A r n), cut.card = A.ncard ∧
      ∀ C : ((compiledGraph H A r n).induce (cut : Set _)ᶜ).ConnectedComponent,
        C.supp.ncard ≤ (1 + 2 * Fintype.card (NonemptySubset (Fin p))) * Nat.card V := by
  apply AnchoredTemplateGluing.withSpares_cut_components H A _ _ _ (by omega)
  intro b
  exact (profileAttachmentIndex_card b.1).trans_le (profileBlockDegree_le hp b.1)

end Proofs

#print axioms compiled_equal_positive_edges
#print axioms compiledGraph_connectivity
#print axioms compiledGraph_coreRetract
#print axioms compiledGraph_cut_components

end EntropyConesInGraphHomomorphismProfiles

