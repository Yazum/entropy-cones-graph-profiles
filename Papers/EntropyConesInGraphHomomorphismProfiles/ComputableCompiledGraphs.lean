import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateTransferStructure
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic

/-!
# Executable codes for the compiled comparison graphs

The output consists of a natural-number order and a Boolean adjacency matrix.
All data are computed from explicit finite enumerations, decidable interfaces,
and a decidable template adjacency relation. Classical choices occur only in
proofs comparing this code with the previously defined mathematical graph.
-/

namespace EntropyConesInGraphHomomorphismProfiles

/-- A finite ordinary simple graph described by executable finite data. -/
structure FiniteGraphCode where
  order : ℕ
  adjacency : Fin order → Fin order → Bool

namespace FiniteGraphCode

/-- Symmetrization and removal of diagonal entries make every code a simple graph. -/
def graph (C : FiniteGraphCode) : SimpleGraph (Fin C.order) where
  Adj u v := u ≠ v ∧ C.adjacency u v = true ∧ C.adjacency v u = true
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (C : FiniteGraphCode) : DecidableRel C.graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ = true ∧ _ = true))

/-- A concrete list of the Boolean matrix entries, useful for serialization. -/
def rows (C : FiniteGraphCode) : List (List Bool) :=
  (List.finRange C.order).map fun u =>
    (List.finRange C.order).map fun v => C.adjacency u v

/-- Sort an explicitly encodable finite type by its natural-number encoding. -/
def enumeration (V : Type*) [Fintype V] [Encodable V] : Fin (Fintype.card V) ≃ V :=
  letI : LinearOrder V := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  (Fintype.orderIsoFinOfCardEq V rfl).toEquiv

/-- Convert a decidable finite graph to an ordinary finite Boolean graph code. -/
def ofGraph {V : Type*} [Fintype V] [Encodable V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : FiniteGraphCode where
  order := Fintype.card V
  adjacency u v := decide (H.Adj (enumeration V u) (enumeration V v))

/-- The executable encoding changes only the names of the vertices. -/
def ofGraphIso {V : Type*} [Fintype V] [Encodable V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : (ofGraph H).graph ≃g H where
  toEquiv := enumeration V
  map_rel_iff' := by
    intro u v
    symm
    change (u ≠ v ∧ decide (H.Adj (enumeration V u) (enumeration V v)) = true ∧
      decide (H.Adj (enumeration V v) (enumeration V u)) = true) ↔ _
    simp only [decide_eq_true_eq]
    constructor
    · exact fun h => h.2.1
    · intro h
      refine ⟨?_, h, H.symm h⟩
      intro he
      exact H.irrefl (he ▸ h)

@[simp] theorem ofGraph_order {V : Type*} [Fintype V] [Encodable V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofGraph H).order = Fintype.card V := rfl

end FiniteGraphCode

namespace ComputableCompiledGraphs

variable {V B : Type*} {J : B → Type*}
variable (A : Set V) (S : ∀ b, J b → Set V)
variable [DecidablePred (· ∈ A)] [∀ b j, DecidablePred (· ∈ S b j)]

/-- The computable version of a copy inside one block. -/
def internalCopy (b : B) : Option (J b) → V → AnchoredTemplateGluing.BlockVertex A S b
  | none, v => .inl v
  | some j, v => if hv : v ∈ A ∪ S b j then .inl v else .inr ⟨j, ⟨v, hv⟩⟩

/-- Identify just the common anchors, using the supplied decision procedure. -/
def blockMap (b : B) (x : AnchoredTemplateGluing.BlockVertex A S b) :
    AnchoredTemplateGluing.Vertex A S :=
  if hx : TemplateGluing.label (fun j => A ∪ S b j) x ∈ A then
    .inl ⟨TemplateGluing.label _ x, hx⟩ else .inr ⟨b, ⟨x, hx⟩⟩

/-- The actual executable vertex map of a template copy. -/
def copyMap (b : B) (j : Option (J b)) (v : V) :
    AnchoredTemplateGluing.Vertex A S :=
  blockMap A S b (internalCopy A S b j v)

@[simp] theorem internalCopy_eq (b : B) (j : Option (J b)) (v : V) :
    internalCopy A S b j v = TemplateGluing.copyVertex (fun t => A ∪ S b t) j v := by
  cases j with
  | none => rfl
  | some j =>
    by_cases hv : v ∈ A ∪ S b j
    · simp [internalCopy, TemplateGluing.copyVertex, TemplateGluing.copyMap, hv]
    · simp [internalCopy, TemplateGluing.copyVertex, TemplateGluing.copyMap, hv]

omit [∀ b j, DecidablePred (· ∈ S b j)] in
@[simp] theorem blockMap_eq (b : B) (x : AnchoredTemplateGluing.BlockVertex A S b) :
    blockMap A S b x = AnchoredTemplateGluing.blockMap A S b x := by
  unfold blockMap AnchoredTemplateGluing.blockMap
  split <;> rfl

@[simp] theorem copyMap_eq (b : B) (j : Option (J b)) (v : V) :
    copyMap A S b j v = AnchoredTemplateGluing.copyVertex A S b j v := by
  simp only [copyMap, internalCopy_eq, blockMap_eq]
  rfl

/-- Finite existential adjacency, whose decision procedure enumerates template copies. -/
def graph (H : SimpleGraph V) : SimpleGraph (AnchoredTemplateGluing.Vertex A S) where
  Adj x y := ∃ b, ∃ j : Option (J b), ∃ u v : V,
    H.Adj u v ∧ copyMap A S b j u = x ∧ copyMap A S b j v = y
  symm := by
    rintro x y ⟨b, j, u, v, huv, hx, hy⟩
    exact ⟨b, j, v, u, H.symm huv, hy, hx⟩
  loopless := ⟨by
    rintro x ⟨b, j, u, v, huv, hu, hv⟩
    have huv' : u = v := (AnchoredTemplateGluing.copyVertex A S b j).injective (by
      simpa only [copyMap_eq] using hu.trans hv.symm)
    exact H.irrefl (huv' ▸ huv)⟩

instance [Fintype V] [Fintype B] [∀ b, Fintype (J b)]
    [Encodable V] [Encodable B] [∀ b, Encodable (J b)]
    (H : SimpleGraph V) [DecidableRel H.Adj] : DecidableRel (graph A S H).Adj := by
  letI : DecidableEq (AnchoredTemplateGluing.Vertex A S) :=
    Encodable.decidableEqOfEncodable _
  intro x y
  exact inferInstanceAs (Decidable (∃ b, ∃ j : Option (J b), ∃ u v : V,
    H.Adj u v ∧ copyMap A S b j u = x ∧ copyMap A S b j v = y))

theorem graph_eq (H : SimpleGraph V) :
    graph A S H = AnchoredTemplateGluing.graph H A S := by
  ext x y
  change (∃ b, ∃ j : Option (J b), ∃ u v : V,
    H.Adj u v ∧ copyMap A S b j u = x ∧ copyMap A S b j v = y) ↔ _
  simp only [copyMap_eq, AnchoredTemplateGluing.graph_adj]

/-- Executable finite data for the entire anchored collection of template blocks. -/
def code [Fintype V] [Fintype B] [∀ b, Fintype (J b)]
    [Encodable V] [Encodable B] [∀ b, Encodable (J b)]
    (H : SimpleGraph V) [DecidableRel H.Adj] : FiniteGraphCode :=
  FiniteGraphCode.ofGraph (graph A S H)

/-- The output code realizes exactly the mathematical graph, including empty interfaces. -/
noncomputable def codeIso [Fintype V] [Fintype B] [∀ b, Fintype (J b)]
    [Encodable V] [Encodable B] [∀ b, Encodable (J b)]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (code A S H).graph ≃g AnchoredTemplateGluing.graph H A S :=
  by
    rw [← graph_eq A S H]
    exact FiniteGraphCode.ofGraphIso (graph A S H)

instance withSparesIndexEncodable [∀ b, Encodable (J b)] (b : B ⊕ Fin 2) :
    Encodable (AnchoredTemplateGluing.WithSparesIndex J b) := by
  cases b <;> dsimp [AnchoredTemplateGluing.WithSparesIndex] <;> infer_instance

instance withSparesInterfacesDecidable (b : B ⊕ Fin 2)
    (j : AnchoredTemplateGluing.WithSparesIndex J b) :
    DecidablePred (· ∈ AnchoredTemplateGluing.withSparesInterfaces S b j) := by
  cases b with
  | inl b => exact inferInstanceAs (DecidablePred (· ∈ S b j))
  | inr b => exact j.elim

/-- The executable code includes the two literal spare template blocks. -/
def withSparesCode [Fintype V] [Fintype B] [∀ b, Fintype (J b)]
    [Encodable V] [Encodable B] [∀ b, Encodable (J b)]
    (H : SimpleGraph V) [DecidableRel H.Adj] : FiniteGraphCode :=
  code A (AnchoredTemplateGluing.withSparesInterfaces S) H

noncomputable def withSparesCodeIso [Fintype V] [Fintype B] [∀ b, Fintype (J b)]
    [Encodable V] [Encodable B] [∀ b, Encodable (J b)]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (withSparesCode A S H).graph ≃g AnchoredTemplateGluing.withSparesGraph H A S :=
  codeIso A (AnchoredTemplateGluing.withSparesInterfaces S) H

end ComputableCompiledGraphs
end EntropyConesInGraphHomomorphismProfiles




