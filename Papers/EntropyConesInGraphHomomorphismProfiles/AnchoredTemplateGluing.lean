import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateConnectivity

/-!
# Template blocks joined at common anchors

Each block is a central template with attached copies. Its attachment sets also
contain the anchors. Different blocks are then identified only at equal anchor
labels. The block index is retained on every other vertex.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V B : Type*} {J : B → Type*}

abbrev BlockVertex (A : Set V) (S : ∀ b, J b → Set V) (b : B) :=
  TemplateGluing.Vertex (fun j => A ∪ S b j)

/-- Common anchors and the nonanchor vertices of each separate block. -/
abbrev Vertex (A : Set V) (S : ∀ b, J b → Set V) :=
  A ⊕ (Σ b, {x : BlockVertex A S b //
    TemplateGluing.label (fun j => A ∪ S b j) x ∉ A})

def label (A : Set V) (S : ∀ b, J b → Set V) : Vertex A S → V
  | .inl a => a.1
  | .inr ⟨_, x⟩ => TemplateGluing.label _ x.1

theorem block_anchor_unique (A : Set V) (S : ∀ b, J b → Set V) (b : B)
    (x : BlockVertex A S b)
    (hx : TemplateGluing.label (fun j => A ∪ S b j) x ∈ A) :
    Sum.inl (TemplateGluing.label (fun j => A ∪ S b j) x) = x := by
  cases x with
  | inl v => rfl
  | inr x =>
    obtain ⟨j, v, hv⟩ := x
    exact (hv (Or.inl hx)).elim

noncomputable def blockMap (A : Set V) (S : ∀ b, J b → Set V) (b : B)
    (x : BlockVertex A S b) : Vertex A S :=
  if hx : TemplateGluing.label (fun j => A ∪ S b j) x ∈ A
  then .inl ⟨TemplateGluing.label _ x, hx⟩
  else .inr ⟨b, ⟨x, hx⟩⟩

@[simp] theorem label_blockMap (A : Set V) (S : ∀ b, J b → Set V) (b : B)
    (x : BlockVertex A S b) : label A S (blockMap A S b x) = TemplateGluing.label _ x := by
  unfold blockMap
  split <;> rfl

theorem blockMap_injective (A : Set V) (S : ∀ b, J b → Set V) (b : B) :
    Function.Injective (blockMap A S b) := by
  intro x y h
  have hl : TemplateGluing.label (fun j => A ∪ S b j) x =
      TemplateGluing.label (fun j => A ∪ S b j) y := by
    simpa using congrArg (label A S) h
  by_cases hx : TemplateGluing.label (fun j => A ∪ S b j) x ∈ A
  · have hy : TemplateGluing.label (fun j => A ∪ S b j) y ∈ A := by
      exact hl ▸ hx
    rw [← block_anchor_unique A S b x hx, ← block_anchor_unique A S b y hy, hl]
  · have hy : TemplateGluing.label (fun j => A ∪ S b j) y ∉ A := by
      exact hl ▸ hx
    simpa only [blockMap, dif_neg hx, dif_neg hy, Sum.inr.injEq,
      Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] using h

noncomputable def blockVertex (A : Set V) (S : ∀ b, J b → Set V) (b : B) :
    BlockVertex A S b ↪ Vertex A S :=
  ⟨blockMap A S b, blockMap_injective A S b⟩

noncomputable def copyVertex (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) : V ↪ Vertex A S :=
  (TemplateGluing.copyVertex (fun t => A ∪ S b t) j).trans (blockVertex A S b)

@[simp] theorem label_copyVertex (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) :
    label A S (copyVertex A S b j v) = v := by
  exact (label_blockMap A S b _).trans (TemplateGluing.label_copyVertex _ _ _)

theorem copyVertex_of_mem (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) (hv : v ∈ A) :
    copyVertex A S b j v = Sum.inl ⟨v, hv⟩ := by
  simp [copyVertex, blockVertex, blockMap, hv]

theorem copyVertex_of_notMem (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) (hv : v ∉ A) :
    copyVertex A S b j v =
      Sum.inr ⟨b, ⟨TemplateGluing.copyVertex (fun t => A ∪ S b t) j v,
        by simpa using hv⟩⟩ := by
  simp [copyVertex, blockVertex, blockMap, hv]

noncomputable def graph (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) :
    SimpleGraph (Vertex A S) :=
  ⨆ p : Σ b, Option (J b), H.map (copyVertex A S p.1 p.2)

theorem graph_adj (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (x y : Vertex A S) :
    (graph H A S).Adj x y ↔
      ∃ b, ∃ j : Option (J b), ∃ u v : V,
        H.Adj u v ∧ copyVertex A S b j u = x ∧ copyVertex A S b j v = y := by
  simp only [graph, SimpleGraph.iSup_adj, SimpleGraph.map_adj, Sigma.exists]

noncomputable def projection (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) :
    graph H A S →g H where
  toFun := label A S
  map_rel' := by
    intro x y h
    obtain ⟨b, j, u, v, huv, rfl, rfl⟩ := (graph_adj H A S x y).mp h
    simpa using huv

@[simp] theorem projection_apply (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (x : Vertex A S) : projection H A S x = label A S x := rfl

noncomputable def copy (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) : H ↪g graph H A S where
  toEmbedding := copyVertex A S b j
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      simpa using (projection H A S).map_adj h
    · exact fun h => (graph_adj H A S _ _).mpr ⟨b, j, u, v, h, rfl, rfl⟩

@[simp] theorem copy_apply (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (v : V) : copy H A S b j v = copyVertex A S b j v := rfl

@[simp] theorem projection_copy (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) :
    (projection H A S).comp (copy H A S b j).toHom = SimpleGraph.Hom.id := by
  ext v
  exact label_copyVertex A S b j v

theorem exists_copy_vertex [Nonempty B] (A : Set V) (S : ∀ b, J b → Set V)
    (x : Vertex A S) : ∃ b, ∃ j : Option (J b), ∃ v, copyVertex A S b j v = x := by
  cases x with
  | inl a =>
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨b, none, a.1, copyVertex_of_mem A S b none a.1 a.2⟩
  | inr x =>
    obtain ⟨b, x, hx⟩ := x
    obtain ⟨j, v, rfl⟩ := TemplateGluing.exists_copy_vertex (fun t => A ∪ S b t) x
    refine ⟨b, j, v, ?_⟩
    exact copyVertex_of_notMem A S b j v (by simpa using hx)

theorem block_eq_of_copy_eq (A : Set V) (S : ∀ b, J b → Set V)
    {b c : B} {j : Option (J b)} {k : Option (J c)} {u v : V}
    (hu : u ∉ A) (h : copyVertex A S b j u = copyVertex A S c k v) : b = c := by
  have huv : u = v := by simpa using congrArg (label A S) h
  have hv : v ∉ A := huv ▸ hu
  rw [copyVertex_of_notMem A S b j u hu, copyVertex_of_notMem A S c k v hv] at h
  exact congrArg Sigma.fst (Sum.inr.inj h)

noncomputable def copyEdge (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (e : H.edgeSet) : (graph H A S).edgeSet :=
  (copy H A S b j).toHom.mapEdgeSet e

theorem copyEdge_val (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (j : Option (J b)) (e : H.edgeSet) :
    (copyEdge H A S b j e).val =
      Sym2.map (blockVertex A S b)
        (TemplateGluing.copyEdge H (fun t => A ∪ S b t) j e).val := by
  change Sym2.map (copyVertex A S b j) e.val =
    Sym2.map (blockVertex A S b)
      (Sym2.map (TemplateGluing.copyVertex (fun t => A ∪ S b t) j) e.val)
  rw [Sym2.map_map]
  rfl

theorem copyEdge_surjective (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) :
    Function.Surjective
      (fun p : (Σ b, Option (J b)) × H.edgeSet => copyEdge H A S p.1.1 p.1.2 p.2) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨b, j, u, v, huv, rfl, rfl⟩ := (graph_adj H A S x y).mp (by simpa using he)
    exact ⟨⟨⟨b, j⟩, ⟨s(u, v), by simpa using huv⟩⟩, rfl⟩

theorem copyEdge_injective (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j)) :
    Function.Injective
      (fun p : (Σ b, Option (J b)) × H.edgeSet => copyEdge H A S p.1.1 p.1.2 p.2) := by
  rintro ⟨⟨b, j⟩, e⟩ ⟨⟨c, k⟩, f⟩ h
  change copyEdge H A S b j e = copyEdge H A S c k f at h
  obtain ⟨u, hu, hue⟩ :=
    SimpleGraph.IsIndepSet.nonempty_mem_compl_mem_edge H hA e.property
  have hm : copyVertex A S b j u ∈ (copyEdge H A S c k f).val := by
    rw [← h]
    change copyVertex A S b j u ∈ Sym2.map (copyVertex A S b j) e.val
    exact Sym2.mem_map.mpr ⟨u, hue, rfl⟩
  change copyVertex A S b j u ∈ Sym2.map (copyVertex A S c k) f.val at hm
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hm
  have hbc : b = c := block_eq_of_copy_eq A S hu hv.symm
  subst c
  have he : TemplateGluing.copyEdge H (fun t => A ∪ S b t) j e =
      TemplateGluing.copyEdge H (fun t => A ∪ S b t) k f := by
    apply Subtype.ext
    apply (blockVertex A S b).sym2Map.injective
    have hh := congrArg Subtype.val h
    simpa only [copyEdge_val] using hh
  have hp : (j, e) = (k, f) :=
    TemplateGluing.copyEdge_injective H (fun t => A ∪ S b t) (hS b)
      (a₁ := (j, e)) (a₂ := (k, f)) he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rfl

/-- Every graph edge belongs to exactly one original template copy. -/
noncomputable def edgeEquiv (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j)) :
    (Σ b, Option (J b)) × H.edgeSet ≃ (graph H A S).edgeSet :=
  Equiv.ofBijective (fun p => copyEdge H A S p.1.1 p.1.2 p.2)
    ⟨copyEdge_injective H A S hA hS, copyEdge_surjective H A S⟩

theorem edgeSet_ncard [Fintype B] [∀ b, Finite (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j)) :
    (graph H A S).edgeSet.ncard =
      (∑ b, (Nat.card (J b) + 1)) * H.edgeSet.ncard := by
  have hcard : Nat.card (Σ b, Option (J b)) = ∑ b, (Nat.card (J b) + 1) := by
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro b _
    letI := Fintype.ofFinite (J b)
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  have h := Nat.card_congr (edgeEquiv H A S hA hS)
  simpa only [Nat.card_prod, hcard, Nat.card_coe_set_eq] using h.symm

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

