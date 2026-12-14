import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTemplateGluing

/-!
# Exact connectivity and bounded components of anchored template blocks
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V B : Type*} {J : B → Type*}
variable [Fintype V]

/-- The actual common anchor vertices, each listed once. -/
noncomputable def anchors (A : Set V) (S : ∀ b, J b → Set V) : Finset (Vertex A S) :=
  Finset.univ.map Function.Embedding.inl

@[simp] theorem mem_anchors_inl (A : Set V) (S : ∀ b, J b → Set V) (a : A) :
    Sum.inl a ∈ anchors A S := by simp [anchors]

@[simp] theorem notMem_anchors_inr (A : Set V) (S : ∀ b, J b → Set V)
    (x : Σ b, {x : BlockVertex A S b // TemplateGluing.label _ x ∉ A}) :
    Sum.inr x ∉ anchors A S := by simp [anchors]

@[simp] theorem card_anchors (A : Set V) (S : ∀ b, J b → Set V) :
    (anchors A S).card = A.ncard := by
  simp only [anchors, Finset.card_map, Finset.card_univ, Set.fintypeCard_eq_ncard]

@[simp] theorem copyVertex_mem_anchors (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) :
    copyVertex A S b j v ∈ anchors A S ↔ v ∈ A := by
  by_cases hv : v ∈ A
  · rw [copyVertex_of_mem A S b j v hv]
    simp [hv]
  · rw [copyVertex_of_notMem A S b j v hv]
    simp [hv]

/-- All copies remain connected after fewer than `k` deletions and meet at a surviving anchor. -/
theorem vertexConnectedAtLeast [Nonempty B] (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (k : ℕ)
    (hH : VertexConnectedAtLeast H k) (hA : k ≤ A.ncard) :
    VertexConnectedAtLeast (graph H A S) k := by
  intro s hs
  have hcard : s.card < (anchors A S).card := by simpa using hs.trans_le hA
  obtain ⟨a, ha, has⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨Sum.inl a, has⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨b, j, v, rfl⟩ := exists_copy_vertex A S x
  have ha' : copy H A S b j a.1 ∉ s := by
    simpa only [copy_apply, copyVertex_of_mem A S b j a.1 a.2] using has
  have hh := reachable_copy_after_delete hH (copy H A S b j) s hs a.1 v ha' hx
  simpa only [copy_apply, copyVertex_of_mem A S b j a.1 a.2] using hh

abbrev DeletedVertex (A : Set V) (S : ∀ b, J b → Set V) :=
  ↥((anchors A S : Set (Vertex A S))ᶜ)

/-- After deleting anchors, the vertex type is precisely the disjoint union of the blocks' interiors. -/
noncomputable def deletedEquiv (A : Set V) (S : ∀ b, J b → Set V) :
    DeletedVertex A S ≃
      (Σ b, {x : BlockVertex A S b // TemplateGluing.label _ x ∉ A}) where
  toFun x := match x with
    | ⟨Sum.inl a, hx⟩ => False.elim (hx (mem_anchors_inl A S a))
    | ⟨Sum.inr x, _⟩ => x
  invFun x := ⟨Sum.inr x, notMem_anchors_inr A S x⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    cases x with
    | inl a => exact (hx (mem_anchors_inl A S a)).elim
    | inr x => rfl
  right_inv _ := rfl

noncomputable def blockTag (A : Set V) (S : ∀ b, J b → Set V)
    (x : DeletedVertex A S) : B := (deletedEquiv A S x).1

@[simp] theorem blockTag_private (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (x : BlockVertex A S b) (hx : TemplateGluing.label _ x ∉ A) :
    blockTag A S ⟨Sum.inr ⟨b, ⟨x, hx⟩⟩, notMem_anchors_inr A S _⟩ = b := rfl

@[simp] theorem blockTag_copyVertex (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) (hv : v ∉ A) :
    blockTag A S ⟨copyVertex A S b j v, by simpa using hv⟩ = b := by
  simp only [copyVertex_of_notMem A S b j v hv, blockTag_private]

/-- No edge crosses the block partition once the common anchors are deleted. -/
theorem blockTag_eq_of_adj (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    {x y : DeletedVertex A S}
    (h : ((graph H A S).induce (anchors A S : Set (Vertex A S))ᶜ).Adj x y) :
    blockTag A S x = blockTag A S y := by
  obtain ⟨b, j, u, v, _, hux, hvy⟩ := (graph_adj H A S x y).mp h
  have hu : u ∉ A := by
    intro hu
    apply x.property
    rw [← hux]
    exact (copyVertex_mem_anchors A S b j u).mpr hu
  have hv : v ∉ A := by
    intro hv
    apply y.property
    rw [← hvy]
    exact (copyVertex_mem_anchors A S b j v).mpr hv
  have hx : (⟨copyVertex A S b j u, by simpa using hu⟩ : DeletedVertex A S) = x :=
    Subtype.ext hux
  have hy : (⟨copyVertex A S b j v, by simpa using hv⟩ : DeletedVertex A S) = y :=
    Subtype.ext hvy
  rw [← hx, ← hy, blockTag_copyVertex A S b j u hu, blockTag_copyVertex A S b j v hv]

theorem blockTag_eq_of_reachable (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    {x y : DeletedVertex A S}
    (h : ((graph H A S).induce (anchors A S : Set (Vertex A S))ᶜ).Reachable x y) :
    blockTag A S x = blockTag A S y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (blockTag_eq_of_adj H A S h).trans ih

/-- Two distinct nonempty blocks suffice for the anchors to be a genuine cut.
In the transfer construction they can be the two separately appended copies. -/
theorem vertexCut_anchors (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b c : B) (hbc : b ≠ c) (z : V) (hz : z ∉ A) :
    VertexCut (graph H A S) (anchors A S) := by
  refine ⟨⟨copyVertex A S b none z, by simpa using hz⟩,
    ⟨copyVertex A S c none z, by simpa using hz⟩, ?_⟩
  intro h
  exact hbc (by
    simpa only [blockTag_copyVertex A S b none z hz, blockTag_copyVertex A S c none z hz]
      using blockTag_eq_of_reachable H A S h)

/-- Exactly `k`-connected, with the displayed anchor set as a minimum cut. -/
theorem vertexConnectivityExactly (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (k : ℕ) (hH : VertexConnectedAtLeast H k)
    (hA : A.ncard = k) (b c : B) (hbc : b ≠ c) (z : V) (hz : z ∉ A) :
    VertexConnectivityExactly (graph H A S) k := by
  letI : Nonempty B := ⟨b⟩
  refine ⟨vertexConnectedAtLeast H A S k hH hA.ge, anchors A S, ?_,
    vertexCut_anchors H A S b c hbc z hz⟩
  simpa using hA

/-- Every surviving component is contained in one block. This is independent of
the number of blocks and of the multiplicities used in an information inequality. -/
theorem component_ncard_le_block [∀ b, Finite (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (C : ((graph H A S).induce (anchors A S : Set (Vertex A S))ᶜ).ConnectedComponent) :
    ∃ b, C.supp.ncard ≤ (Nat.card (J b) + 1) * Nat.card V := by
  obtain ⟨x, hx⟩ := C.nonempty_supp
  let b := blockTag A S x
  letI := Fintype.ofFinite (J b)
  let f : {y : BlockVertex A S b // TemplateGluing.label _ y ∉ A} →
      DeletedVertex A S := fun y => (deletedEquiv A S).symm ⟨b, y⟩
  have hf : Function.Injective f := by
    intro y z hyz
    have h := (deletedEquiv A S).symm.injective hyz
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  have hsub : C.supp ⊆ Set.range f := by
    intro y hy
    have hreach : ((graph H A S).induce (anchors A S : Set (Vertex A S))ᶜ).Reachable y x :=
      SimpleGraph.ConnectedComponent.exact (hy.trans hx.symm)
    have htag : (deletedEquiv A S y).1 = b := blockTag_eq_of_reachable H A S hreach
    generalize hz : deletedEquiv A S y = z at htag
    obtain ⟨b', z⟩ := z
    dsimp at htag
    subst b'
    refine ⟨z, ?_⟩
    apply (deletedEquiv A S).injective
    simpa only [f, Equiv.apply_symm_apply] using hz.symm
  refine ⟨b, ?_⟩
  calc
    C.supp.ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
    _ = Nat.card {y : BlockVertex A S b // TemplateGluing.label _ y ∉ A} :=
      Set.ncard_range_of_injective hf
    _ ≤ Nat.card (BlockVertex A S b) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ (Nat.card (J b) + 1) * Nat.card V := by
      simpa only [Fintype.card_eq_nat_card] using
        TemplateGluing.card_vertex_le (fun j => A ∪ S b j)

theorem component_ncard_le [∀ b, Finite (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (M : ℕ) (hM : ∀ b, Nat.card (J b) + 1 ≤ M)
    (C : ((graph H A S).induce (anchors A S : Set (Vertex A S))ᶜ).ConnectedComponent) :
    C.supp.ncard ≤ M * Nat.card V := by
  obtain ⟨b, hb⟩ := component_ncard_le_block H A S C
  exact hb.trans (Nat.mul_le_mul_right _ (hM b))

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

