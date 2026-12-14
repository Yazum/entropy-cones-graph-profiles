import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTemplateConnectivity
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphCore

/-!
# Two spare copies and the graph-structural part of transfer

This module appends two actual one-copy blocks. Template existence is not
assumed to be proved here: connectivity and rigidity are explicit inputs.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

universe u v w
variable {V : Type u} {B : Type v} {J : B → Type w}

/-- The two new block indices have no internally attached copies. -/
def WithSparesIndex (J : B → Type w) : B ⊕ Fin 2 → Type w
  | .inl b => J b
  | .inr _ => PEmpty

instance [∀ b, Fintype (J b)] (b : B ⊕ Fin 2) : Fintype (WithSparesIndex J b) := by
  cases b <;> dsimp [WithSparesIndex] <;> infer_instance

def withSparesInterfaces (S : ∀ b, J b → Set V) :
    ∀ b, WithSparesIndex J b → Set V
  | .inl b, j => S b j
  | .inr _, j => PEmpty.elim j

noncomputable def withSparesGraph (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) :
    SimpleGraph (Vertex A (withSparesInterfaces S)) :=
  graph H A (withSparesInterfaces S)

theorem withSpares_independent (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j)) :
    ∀ b j, H.IsIndepSet (A ∪ withSparesInterfaces S b j) := by
  intro b j
  cases b with
  | inl b => exact hS b j
  | inr b => exact j.elim

theorem total_copies_withSpares [Fintype B] [∀ b, Fintype (J b)] :
    (∑ b : B ⊕ Fin 2, (Nat.card (WithSparesIndex J b) + 1)) =
      (∑ b : B, (Nat.card (J b) + 1)) + 2 := by
  simp [Fintype.sum_sum_type, WithSparesIndex]

theorem withSpares_edgeSet_ncard [Fintype B] [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j)) :
    (withSparesGraph H A S).edgeSet.ncard =
      ((∑ b, (Nat.card (J b) + 1)) + 2) * H.edgeSet.ncard := by
  change (graph H A (withSparesInterfaces S)).edgeSet.ncard = _
  rw [edgeSet_ncard H A _ hA (withSpares_independent H A S hS), total_copies_withSpares]

theorem withSpares_edges_pos [Fintype B] [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j))
    (hE : 0 < H.edgeSet.ncard) : 0 < (withSparesGraph H A S).edgeSet.ncard := by
  rw [withSpares_edgeSet_ncard H A S hA hS]
  exact Nat.mul_pos (by omega) hE

/-- The two separately appended copies make the common anchors a minimum cut,
even if the original product has no factors. -/
theorem withSpares_vertexConnectivityExactly [Fintype V]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (k : ℕ) (hH : VertexConnectedAtLeast H k) (hA : A.ncard = k)
    (z : V) (hz : z ∉ A) :
    VertexConnectivityExactly (withSparesGraph H A S) k :=
  vertexConnectivityExactly H A (withSparesInterfaces S) k hH hA
    (Sum.inr 0) (Sum.inr 1) (by simp) z hz

noncomputable def withSpares_coreRetract (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (hH : EndomorphismRigid H) :
    CoreRetract H (withSparesGraph H A S) :=
  coreRetract H A (withSparesInterfaces S) hH (Sum.inr 0)

/-- The cut has exactly the anchor count and every surviving component has at
most `M * |V(H)|` vertices, regardless of the number of product factors. -/
theorem withSpares_cut_components [Fintype V] [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (M : ℕ) (hM : ∀ b, Nat.card (J b) + 1 ≤ M) (hMpos : 1 ≤ M) :
    ∃ cut : Finset (Vertex A (withSparesInterfaces S)),
      cut.card = A.ncard ∧
      ∀ C : ((withSparesGraph H A S).induce (cut : Set _)ᶜ).ConnectedComponent,
        C.supp.ncard ≤ M * Nat.card V := by
  refine ⟨anchors A (withSparesInterfaces S), card_anchors _ _, ?_⟩
  intro C
  apply component_ncard_le H A (withSparesInterfaces S) M ?_ C
  intro b
  cases b with
  | inl b => exact hM b
  | inr b => simpa [WithSparesIndex] using hMpos

/-- Equal total template multiplicities on the two sides give equal positive
ordinary edge counts after the same two spare copies are appended. -/
theorem withSpares_equal_positive_edges
    {C : Type*} {L : C → Type*} [Fintype B] [∀ b, Fintype (J b)]
    [Fintype C] [∀ c, Fintype (L c)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) (T : ∀ c, L c → Set V)
    (hA : H.IsIndepSet A) (hS : ∀ b j, H.IsIndepSet (A ∪ S b j))
    (hT : ∀ c j, H.IsIndepSet (A ∪ T c j))
    (hequal : (∑ b, (Nat.card (J b) + 1)) = ∑ c, (Nat.card (L c) + 1))
    (hE : 0 < H.edgeSet.ncard) :
    (withSparesGraph H A S).edgeSet.ncard = (withSparesGraph H A T).edgeSet.ncard ∧
      0 < (withSparesGraph H A S).edgeSet.ncard := by
  constructor
  · rw [withSpares_edgeSet_ncard H A S hA hS, withSpares_edgeSet_ncard H A T hA hT, hequal]
  · exact withSpares_edges_pos H A S hA hS hE

end AnchoredTemplateGluing

/-- Under the source's positive connectivity and a nonanchor vertex, the template
has an edge; no extra edge-positivity premise is needed for its application. -/
theorem template_edges_pos_of_anchors {V : Type*} [Fintype V] (H : SimpleGraph V) (A : Set V)
    (k : ℕ) (hk : 0 < k) (hH : VertexConnectedAtLeast H k)
    (hA : A.ncard = k) (z : V) (hz : z ∉ A) : 0 < H.edgeSet.ncard := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos (s := A)).mp (by omega)
  letI : Nontrivial V := ⟨⟨a, z, by intro h; exact hz (h ▸ ha)⟩⟩
  obtain ⟨v, hav⟩ := (hH.connected hk).preconnected.exists_adj_of_nontrivial a
  exact (Set.ncard_pos (s := H.edgeSet)).mpr ⟨s(a, v), by simpa using hav⟩

end EntropyConesInGraphHomomorphismProfiles

