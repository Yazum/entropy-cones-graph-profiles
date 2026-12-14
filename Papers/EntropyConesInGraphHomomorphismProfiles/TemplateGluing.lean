import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteGraphProfiles
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card

/-!
# Gluing copies of a template along independent interfaces

The vertex type keeps the central copy and tags every unshared vertex of
each attached copy. No vertices with different template labels are identified.
The homomorphism gluing equivalence does not require independent interfaces;
independence is used for disjointness and exact counting of edges.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TemplateGluing

variable {V I W : Type*}

/-- Central vertices together with the private vertices of every attachment. -/
abbrev Vertex (S : I → Set V) := V ⊕ (Σ i, {v : V // v ∉ S i})

/-- Forget the copy tag and retain the original template label. -/
def label (S : I → Set V) : Vertex S → V
  | .inl v => v
  | .inr ⟨_, v⟩ => v.1

/-- The central copy is indexed by none; attached copies are indexed by some. -/
noncomputable def copyMap (S : I → Set V) : Option I → V → Vertex S
  | none, v => .inl v
  | some i, v => if h : v ∈ S i then .inl v else .inr ⟨i, ⟨v, h⟩⟩

@[simp] theorem label_copyMap (S : I → Set V) (j : Option I) (v : V) :
    label S (copyMap S j v) = v := by
  cases j with
  | none => rfl
  | some i => by_cases hv : v ∈ S i <;> simp [copyMap, label, hv]

/-- Each copy retains all of its vertices distinctly. -/
noncomputable def copyVertex (S : I → Set V) (j : Option I) : V ↪ Vertex S where
  toFun := copyMap S j
  inj' u v h := by simpa using congrArg (label S) h

@[simp] theorem label_copyVertex (S : I → Set V) (j : Option I) (v : V) :
    label S (copyVertex S j v) = v := label_copyMap S j v

@[simp] theorem copyVertex_none (S : I → Set V) (v : V) :
    copyVertex S none v = Sum.inl v := rfl

theorem copyVertex_some_of_mem (S : I → Set V) (i : I) (v : V) (hv : v ∈ S i) :
    copyVertex S (some i) v = Sum.inl v := by simp [copyVertex, copyMap, hv]

theorem copyVertex_some_of_notMem (S : I → Set V) (i : I) (v : V) (hv : v ∉ S i) :
    copyVertex S (some i) v = Sum.inr ⟨i, ⟨v, hv⟩⟩ := by simp [copyVertex, copyMap, hv]

theorem label_leftInverse_copy (S : I → Set V) (j : Option I) :
    Function.LeftInverse (label S) (copyVertex S j) := label_copyVertex S j

/-- The ordinary simple graph consisting of all embedded template edges. -/
noncomputable def graph (H : SimpleGraph V) (S : I → Set V) : SimpleGraph (Vertex S) :=
  ⨆ j : Option I, H.map (copyVertex S j)

theorem graph_adj (H : SimpleGraph V) (S : I → Set V) (x y : Vertex S) :
    (graph H S).Adj x y ↔
      ∃ j : Option I, ∃ u v : V, H.Adj u v ∧ copyVertex S j u = x ∧ copyVertex S j v = y := by
  simp only [graph, SimpleGraph.iSup_adj, SimpleGraph.map_adj]

/-- The label projection is a graph homomorphism, without independence assumptions. -/
noncomputable def projection (H : SimpleGraph V) (S : I → Set V) : graph H S →g H where
  toFun := label S
  map_rel' := by
    intro x y h
    obtain ⟨j, u, v, huv, rfl, rfl⟩ := (graph_adj H S x y).mp h
    simpa using huv

@[simp] theorem projection_apply (H : SimpleGraph V) (S : I → Set V) (x : Vertex S) :
    projection H S x = label S x := rfl

/-- Each copy is an induced graph embedding; the label projection reflects its edges. -/
noncomputable def copy (H : SimpleGraph V) (S : I → Set V) (j : Option I) :
    H ↪g graph H S where
  toEmbedding := copyVertex S j
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      simpa using (projection H S).map_adj h
    · intro h
      exact (graph_adj H S _ _).mpr ⟨j, u, v, h, rfl, rfl⟩

@[simp] theorem copy_apply (H : SimpleGraph V) (S : I → Set V) (j : Option I) (v : V) :
    copy H S j v = copyVertex S j v := rfl

@[simp] theorem projection_copy (H : SimpleGraph V) (S : I → Set V) (j : Option I) :
    (projection H S).comp (copy H S j).toHom = SimpleGraph.Hom.id := by
  ext v
  exact label_copyVertex S j v

theorem exists_copy_vertex (S : I → Set V) (x : Vertex S) :
    ∃ j : Option I, ∃ v : V, copyVertex S j v = x := by
  cases x with
  | inl v => exact ⟨none, v, rfl⟩
  | inr x =>
    rcases x with ⟨i, v, hv⟩
    exact ⟨some i, v, copyVertex_some_of_notMem S i v hv⟩

theorem copies_cover (S : I → Set V) :
    (⋃ j : Option I, Set.range (copyVertex S j)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact exists_copy_vertex S x

/-- Vertex homomorphisms on the individual copies, agreeing on every shared root. -/
@[ext] structure CompatibleHoms (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) where
  center : H →g G
  copies : I → (H →g G)
  agree : ∀ i v, v ∈ S i → copies i v = center v

namespace CompatibleHoms

variable {H : SimpleGraph V} {S : I → Set V} {G : SimpleGraph W}

/-- Assemble the agreed vertex values into one assignment on the actual vertex type. -/
def glueFun (f : CompatibleHoms H S G) : Vertex S → W
  | .inl v => f.center v
  | .inr ⟨i, v⟩ => f.copies i v.1

theorem glueFun_copyVertex (f : CompatibleHoms H S G) (j : Option I) (v : V) :
    f.glueFun (copyVertex S j v) =
      match j with | none => f.center v | some i => f.copies i v := by
  cases j with
  | none => rfl
  | some i =>
    by_cases hv : v ∈ S i
    · simpa [copyVertex, copyMap, glueFun, hv] using (f.agree i v hv).symm
    · simp [copyVertex, copyMap, glueFun, hv]

/-- Compatible homomorphisms glue to a homomorphism on the constructed graph. -/
noncomputable def glue (f : CompatibleHoms H S G) : graph H S →g G where
  toFun := f.glueFun
  map_rel' := by
    intro x y h
    obtain ⟨j, u, v, huv, rfl, rfl⟩ := (graph_adj H S x y).mp h
    rw [glueFun_copyVertex, glueFun_copyVertex]
    cases j with
    | none => exact f.center.map_adj huv
    | some i => exact (f.copies i).map_adj huv

end CompatibleHoms

/-- Restrict a homomorphism to the central and attached copies. -/
noncomputable def restrictHom (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (f : graph H S →g G) : CompatibleHoms H S G where
  center := f.comp (copy H S none).toHom
  copies i := f.comp (copy H S (some i)).toHom
  agree i v hv := by
    change f (copyVertex S (some i) v) = f (copyVertex S none v)
    rw [copyVertex_some_of_mem S i v hv, copyVertex_none]

/-- Restriction and compatible gluing give an exact homomorphism equivalence. -/
noncomputable def homEquiv (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    (graph H S →g G) ≃ CompatibleHoms H S G where
  toFun := restrictHom H S G
  invFun := CompatibleHoms.glue
  left_inv f := by
    ext x
    cases x with
    | inl v => rfl
    | inr x =>
      rcases x with ⟨i, v, hv⟩
      change f (copyVertex S (some i) v) = f (Sum.inr ⟨i, ⟨v, hv⟩⟩)
      rw [copyVertex_some_of_notMem S i v hv]
  right_inv f := by
    apply CompatibleHoms.ext
    · ext v
      exact f.glueFun_copyVertex none v
    · funext i
      ext v
      exact f.glueFun_copyVertex (some i) v

/-- Homomorphisms extending a fixed central assignment on one attachment set. -/
abbrev ExtensionHom (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (center : H →g G) (i : I) :=
  {f : H →g G // ∀ v, v ∈ S i → f v = center v}

/-- After fixing the central map, the extensions on different copies are independent choices. -/
def compatibleHomsEquiv (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    CompatibleHoms H S G ≃
      (Σ center : H →g G, ∀ i, ExtensionHom H S G center i) where
  toFun f := ⟨f.center, fun i => ⟨f.copies i, f.agree i⟩⟩
  invFun f := ⟨f.1, fun i => (f.2 i).1, fun i => (f.2 i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem homCount_eq_card_compatible (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    homCount (graph H S) G = Nat.card (CompatibleHoms H S G) :=
  Nat.card_congr (homEquiv H S G)

/-- A private vertex can only come from its own attached copy. -/
theorem index_eq_of_copy_eq_private (S : I → Set V) (i : I) (u : V) (hu : u ∉ S i)
    (j : Option I) (v : V) (h : copyVertex S j v = copyVertex S (some i) u) :
    j = some i := by
  rw [copyVertex_some_of_notMem S i u hu] at h
  cases j with
  | none => cases h
  | some j =>
    by_cases hv : v ∈ S j
    · rw [copyVertex_some_of_mem S j v hv] at h
      cases h
    · rw [copyVertex_some_of_notMem S j v hv] at h
      exact congrArg Option.some (congrArg Sigma.fst (Sum.inr.inj h))

/-- The edge of the glued graph contributed by one template edge in one copy. -/
noncomputable def copyEdge (H : SimpleGraph V) (S : I → Set V) (j : Option I)
    (e : H.edgeSet) : (graph H S).edgeSet :=
  (copy H S j).toHom.mapEdgeSet e

@[simp] theorem copyEdge_val (H : SimpleGraph V) (S : I → Set V) (j : Option I)
    (e : H.edgeSet) :
    (copyEdge H S j e).val = Sym2.map (copyVertex S j) e.val := rfl

@[simp] theorem projection_copyEdge (H : SimpleGraph V) (S : I → Set V) (j : Option I)
    (e : H.edgeSet) : (projection H S).mapEdgeSet (copyEdge H S j e) = e := by
  apply Subtype.ext
  change Sym2.map (label S) (Sym2.map (copyVertex S j) e.val) = e.val
  rw [Sym2.map_map, show label S ∘ copyVertex S j = id from funext (label_copyVertex S j)]
  exact congrFun Sym2.map_id e.val

theorem copyEdge_surjective (H : SimpleGraph V) (S : I → Set V) :
    Function.Surjective (fun p : (Option I) × H.edgeSet => copyEdge H S p.1 p.2) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨j, u, v, huv, rfl, rfl⟩ := (graph_adj H S x y).mp (by simpa using he)
    exact ⟨⟨j, ⟨s(u, v), by simpa using huv⟩⟩, rfl⟩

/-- Independence gives a private endpoint, which identifies an attached edge's copy. -/
theorem index_eq_of_copyEdge_some_eq (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) (i : I) (j : Option I) (e f : H.edgeSet)
    (h : copyEdge H S (some i) e = copyEdge H S j f) : some i = j := by
  obtain ⟨u, hu, hue⟩ := SimpleGraph.IsIndepSet.nonempty_mem_compl_mem_edge H (hS i) e.property
  have hm : copyVertex S (some i) u ∈ (copyEdge H S j f).val := by
    rw [← h, copyEdge_val, Sym2.mem_map]
    exact ⟨u, hue, rfl⟩
  rw [copyEdge_val, Sym2.mem_map] at hm
  obtain ⟨v, _, hv⟩ := hm
  exact (index_eq_of_copy_eq_private S i u hu j v hv).symm

/-- Distinct template edges in distinct copies remain distinct graph edges. -/
theorem copyEdge_injective (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) :
    Function.Injective (fun p : (Option I) × H.edgeSet => copyEdge H S p.1 p.2) := by
  rintro ⟨j, e⟩ ⟨k, f⟩ h
  have hjk : j = k := by
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact (index_eq_of_copyEdge_some_eq H S hS k none f e h.symm).symm
    | some j => exact index_eq_of_copyEdge_some_eq H S hS j k e f h
  have hef : e = f := by
    simpa only [projection_copyEdge] using congrArg (projection H S).mapEdgeSet h
  exact Prod.ext hjk hef

theorem disjoint_copyEdge_ranges (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) {j k : Option I} (hjk : j ≠ k) :
    Disjoint (Set.range (copyEdge H S j)) (Set.range (copyEdge H S k)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨e, rfl⟩ ⟨f, hf⟩
  have hp : (j, e) = (k, f) :=
    copyEdge_injective H S hS (a₁ := (j, e)) (a₂ := (k, f)) hf.symm
  exact hjk (congrArg Prod.fst hp)

/-- Every edge has a unique copy and a unique original template edge. -/
noncomputable def edgeEquiv (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) :
    (Option I) × H.edgeSet ≃ (graph H S).edgeSet :=
  Equiv.ofBijective (fun p => copyEdge H S p.1 p.2)
    ⟨copyEdge_injective H S hS, copyEdge_surjective H S⟩

@[simp] theorem edgeEquiv_apply (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) (j : Option I) (e : H.edgeSet) :
    edgeEquiv H S hS (j, e) = copyEdge H S j e := rfl

/-- Exact edge count: one central copy plus one copy for each attachment. -/
theorem edgeSet_ncard [Finite I] (H : SimpleGraph V) (S : I → Set V)
    (hS : ∀ i, H.IsIndepSet (S i)) :
    (graph H S).edgeSet.ncard = (Nat.card I + 1) * H.edgeSet.ncard := by
  letI := Fintype.ofFinite I
  have hcard : Nat.card (Option I) = Nat.card I + 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  have h := Nat.card_congr (edgeEquiv H S hS)
  simpa only [Nat.card_prod, hcard, Nat.card_coe_set_eq] using h.symm

section Finite

variable [Fintype V] [Fintype I]

theorem card_vertex (S : I → Set V) :
    Fintype.card (Vertex S) =
      Fintype.card V + ∑ i, Fintype.card {v : V // v ∉ S i} := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_sigma]

theorem card_vertex_le (S : I → Set V) :
    Fintype.card (Vertex S) ≤ (Fintype.card I + 1) * Fintype.card V := by
  rw [card_vertex]
  calc
    _ ≤ Fintype.card V + ∑ _i : I, Fintype.card V :=
      Nat.add_le_add_left
        (Finset.sum_le_sum (fun i _ => Fintype.card_subtype_le (fun v : V => v ∉ S i))) _
    _ = _ := by simp [Nat.add_mul, Nat.add_comm]

noncomputable instance [Fintype W] (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    Fintype (CompatibleHoms H S G) :=
  Fintype.ofEquiv (graph H S →g G) (homEquiv H S G)

/-- Ordinary unweighted homomorphism counts factor over the attached copies,
after summing over the common central homomorphism. -/
theorem homCount_eq_sum_prod [Fintype W] (H : SimpleGraph V)
    (S : I → Set V) (G : SimpleGraph W) :
    homCount (graph H S) G =
      ∑ center : H →g G, ∏ i, Nat.card (ExtensionHom H S G center i) := by
  simpa only [Nat.card_sigma, Nat.card_pi] using
    Nat.card_congr ((homEquiv H S G).trans (compatibleHomsEquiv H S G))

end Finite

end TemplateGluing
end EntropyConesInGraphHomomorphismProfiles
