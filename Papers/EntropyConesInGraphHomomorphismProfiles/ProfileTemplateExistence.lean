import Papers.EntropyConesInGraphHomomorphismProfiles.RigidTemplateSearch
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The two explicit rigid templates required by the manuscript

The prescribed finite patterns use label zero for the distinguished row
vertex. All root and anchor labels are distinct positive labels and form
an independent set. Only the required row-to-root star edges are prescribed.
The actual templates are obtained by the certified computable exhaustive
search, so this file adds no template-existence assumption.
-/

namespace EntropyConesInGraphHomomorphismProfiles
namespace ProfileTemplates

private theorem search_size {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k : ℕ) : r ≤ RigidTemplateSearch.order P k 0 := by
  obtain ⟨h, _⟩ := RigidTemplateSearch.template_spec P k 0
  exact h

/-- The prescribed initial pattern is an actual induced embedding in the searched graph. -/
def initialEmbedding {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (k : ℕ) :
    P ↪g RigidTemplateSearch.template P k 0 where
  toEmbedding := Fin.castLEEmb (search_size P k)
  map_rel_iff' := by
    intro u v
    obtain ⟨_, _, hP, _⟩ := RigidTemplateSearch.template_spec P k 0
    exact hP u v

private theorem search_rigid {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k : ℕ) : EndomorphismRigid (RigidTemplateSearch.template P k 0) := by
  obtain ⟨_, _, _, hH, _⟩ := RigidTemplateSearch.template_spec P k 0
  exact hH

private theorem search_connected {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k : ℕ) : VertexConnectedAtLeast (RigidTemplateSearch.template P k 0) k := by
  obtain ⟨_, _, _, _, hH⟩ := RigidTemplateSearch.template_spec P k 0
  exact hH

/-- A loop-free star from label zero to a selected subset of positive labels. -/
def labeledStar {T : Type*} {m : ℕ} (r : T ↪ Fin (m + 1))
    (hzero : ∀ t, r t ≠ 0) (selected : T → Prop) : SimpleGraph (Fin (m + 1)) where
  Adj x y :=
    (x = 0 ∧ ∃ t, selected t ∧ r t = y) ∨ (y = 0 ∧ ∃ t, selected t ∧ r t = x)
  symm := fun _ _ h => h.symm
  loopless := ⟨by
    intro x h
    rcases h with ⟨hx, t, _, ht⟩ | ⟨hx, t, _, ht⟩
    · exact hzero t (ht.trans hx)
    · exact hzero t (ht.trans hx)⟩

instance labeledStar_decidableAdj {T : Type*} [Fintype T] {m : ℕ}
    (r : T ↪ Fin (m + 1)) (hzero : ∀ t, r t ≠ 0)
    (selected : T → Prop) [DecidablePred selected] : DecidableRel (labeledStar r hzero selected).Adj :=
  fun x y => inferInstanceAs (Decidable ((x = 0 ∧ ∃ t, selected t ∧ r t = y) ∨
    (y = 0 ∧ ∃ t, selected t ∧ r t = x)))

theorem labeledStar_nonadj_roots {T : Type*} {m : ℕ}
    (r : T ↪ Fin (m + 1)) (hzero : ∀ t, r t ≠ 0) (selected : T → Prop) (a b : T) :
    ¬(labeledStar r hzero selected).Adj (r a) (r b) := by
  rintro (h | h)
  · exact hzero a h.1
  · exact hzero b h.1

theorem labeledStar_star {T : Type*} {m : ℕ}
    (r : T ↪ Fin (m + 1)) (hzero : ∀ t, r t ≠ 0) (selected : T → Prop)
    (a : T) (ha : selected a) : (labeledStar r hzero selected).Adj 0 (r a) :=
  Or.inl ⟨rfl, a, ha, rfl⟩

/-- The ordered `p*k` roots occupy all positive pattern labels. -/
def groupedPatternRoots (p k : ℕ) : (Fin p × Fin k) ↪ Fin (p * k + 1) :=
  finProdFinEquiv.toEmbedding.trans (Fin.succEmb (p * k))

theorem groupedPatternRoots_ne_zero (p k : ℕ) (q : Fin p × Fin k) :
    groupedPatternRoots p k q ≠ 0 :=
  Fin.succ_ne_zero _

def groupedPattern (p k : ℕ) : SimpleGraph (Fin (p * k + 1)) :=
  labeledStar (groupedPatternRoots p k) (groupedPatternRoots_ne_zero p k)
    (fun q => q.2.val = 0)

instance groupedPattern_decidableAdj (p k : ℕ) : DecidableRel (groupedPattern p k).Adj := by
  unfold groupedPattern
  infer_instance

def groupedOrder (p k : ℕ) : ℕ := RigidTemplateSearch.order (groupedPattern p k) k 0

def groupedGraph (p k : ℕ) : SimpleGraph (Fin (groupedOrder p k)) :=
  RigidTemplateSearch.template (groupedPattern p k) k 0

def groupedRoots (p k : ℕ) : (Fin p × Fin k) ↪ Fin (groupedOrder p k) :=
  (groupedPatternRoots p k).trans (initialEmbedding (groupedPattern p k) k).toEmbedding

def groupedRow (p k : ℕ) : Fin (groupedOrder p k) :=
  initialEmbedding (groupedPattern p k) k 0

theorem groupedGraph_rigid (p k : ℕ) : EndomorphismRigid (groupedGraph p k) :=
  search_rigid (groupedPattern p k) k

theorem groupedGraph_vertexConnected (p k : ℕ) : VertexConnectedAtLeast (groupedGraph p k) k :=
  search_connected (groupedPattern p k) k

theorem groupedRoots_independent (p k : ℕ) :
    (groupedGraph p k).IsIndepSet (Set.range (groupedRoots p k)) := by
  apply ((groupedGraph p k).isIndepSet_iff).mpr
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ _ h
  have hp := (initialEmbedding (groupedPattern p k) k).map_rel_iff.mp h
  exact labeledStar_nonadj_roots (groupedPatternRoots p k)
    (groupedPatternRoots_ne_zero p k) (fun q => q.2.val = 0) a b hp

theorem groupedRow_not_root (p k : ℕ) :
    groupedRow p k ∉ Set.range (groupedRoots p k) := by
  rintro ⟨q, hq⟩
  exact groupedPatternRoots_ne_zero p k q ((initialEmbedding (groupedPattern p k) k).injective hq)

theorem grouped_star (p k : ℕ) (hk : 0 < k) (i : Fin p) :
    (groupedGraph p k).Adj (groupedRow p k) (groupedRoots p k (i, ⟨0, hk⟩)) :=
  (initialEmbedding (groupedPattern p k) k).toHom.map_adj
    (labeledStar_star (groupedPatternRoots p k) (groupedPatternRoots_ne_zero p k)
      (fun q => q.2.val = 0) (i, ⟨0, hk⟩) rfl)

theorem grouped_edges_pos (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    0 < (groupedGraph p k).edgeSet.ncard := by
  exact (Set.ncard_pos (s := (groupedGraph p k).edgeSet)).mpr ⟨s(groupedRow p k, groupedRoots p k (⟨0, hp⟩, ⟨0, hk⟩)),
    by simpa using grouped_star p k hk ⟨0, hp⟩⟩

/-- Transfer roots and anchors occupy separate positive labels. -/
def transferPatternLabels (p k : ℕ) : (Fin p ⊕ Fin k) ↪ Fin (p + k + 1) :=
  finSumFinEquiv.toEmbedding.trans (Fin.succEmb (p + k))

theorem transferPatternLabels_ne_zero (p k : ℕ) (q : Fin p ⊕ Fin k) :
    transferPatternLabels p k q ≠ 0 :=
  Fin.succ_ne_zero _

def transferSelected {p k : ℕ} : Fin p ⊕ Fin k → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

instance transferSelected_decidable {p k : ℕ} : DecidablePred (@transferSelected p k) := by
  intro q
  cases q <;> dsimp only [transferSelected] <;> infer_instance

def transferPattern (p k : ℕ) : SimpleGraph (Fin (p + k + 1)) :=
  labeledStar (transferPatternLabels p k) (transferPatternLabels_ne_zero p k) transferSelected

instance transferPattern_decidableAdj (p k : ℕ) : DecidableRel (transferPattern p k).Adj := by
  unfold transferPattern
  infer_instance

def transferOrder (p k : ℕ) : ℕ := RigidTemplateSearch.order (transferPattern p k) k 0

def transferGraph (p k : ℕ) : SimpleGraph (Fin (transferOrder p k)) :=
  RigidTemplateSearch.template (transferPattern p k) k 0

def transferLabels (p k : ℕ) : (Fin p ⊕ Fin k) ↪ Fin (transferOrder p k) :=
  (transferPatternLabels p k).trans (initialEmbedding (transferPattern p k) k).toEmbedding

def transferRoots (p k : ℕ) : Fin p ↪ Fin (transferOrder p k) :=
  Function.Embedding.inl.trans (transferLabels p k)

def transferAnchors (p k : ℕ) : Fin k ↪ Fin (transferOrder p k) :=
  Function.Embedding.inr.trans (transferLabels p k)

def transferRow (p k : ℕ) : Fin (transferOrder p k) :=
  initialEmbedding (transferPattern p k) k 0

theorem transferGraph_rigid (p k : ℕ) : EndomorphismRigid (transferGraph p k) :=
  search_rigid (transferPattern p k) k

theorem transferGraph_vertexConnected (p k : ℕ) : VertexConnectedAtLeast (transferGraph p k) k :=
  search_connected (transferPattern p k) k

theorem transferLabels_independent (p k : ℕ) :
    (transferGraph p k).IsIndepSet (Set.range (transferLabels p k)) := by
  apply ((transferGraph p k).isIndepSet_iff).mpr
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ _ h
  have hp := (initialEmbedding (transferPattern p k) k).map_rel_iff.mp h
  exact labeledStar_nonadj_roots (transferPatternLabels p k)
    (transferPatternLabels_ne_zero p k) transferSelected a b hp

theorem transferRow_not_labels (p k : ℕ) :
    transferRow p k ∉ Set.range (transferLabels p k) := by
  rintro ⟨q, hq⟩
  exact transferPatternLabels_ne_zero p k q
    ((initialEmbedding (transferPattern p k) k).injective hq)

theorem transfer_star (p k : ℕ) (i : Fin p) :
    (transferGraph p k).Adj (transferRow p k) (transferRoots p k i) :=
  (initialEmbedding (transferPattern p k) k).toHom.map_adj
    (labeledStar_star (transferPatternLabels p k) (transferPatternLabels_ne_zero p k)
      transferSelected (Sum.inl i) trivial)

theorem transfer_roots_anchors_disjoint (p k : ℕ) :
    Disjoint (Set.range (transferRoots p k)) (Set.range (transferAnchors p k)) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨i, hi⟩ ⟨j, hj⟩
  have h := (transferLabels p k).injective (hi.trans hj.symm)
  change (Sum.inl i : Fin p ⊕ Fin k) = Sum.inr j at h
  cases h

theorem transfer_labels_eq_union (p k : ℕ) :
    Set.range (transferLabels p k) =
      Set.range (transferRoots p k) ∪ Set.range (transferAnchors p k) := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    cases q with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

theorem transfer_roots_anchors_independent (p k : ℕ) :
    (transferGraph p k).IsIndepSet
      (Set.range (transferRoots p k) ∪ Set.range (transferAnchors p k)) := by
  rw [← transfer_labels_eq_union]
  exact transferLabels_independent p k

theorem transferRow_not_roots_or_anchors (p k : ℕ) :
    transferRow p k ∉
      Set.range (transferRoots p k) ∪ Set.range (transferAnchors p k) := by
  rw [← transfer_labels_eq_union]
  exact transferRow_not_labels p k

theorem transfer_anchorSet_ncard (p k : ℕ) :
    (Set.range (transferAnchors p k)).ncard = k := by
  rw [Set.ncard_range_of_injective (transferAnchors p k).injective, Nat.card_fin]

theorem transfer_edges_pos (p k : ℕ) (hp : 0 < p) :
    0 < (transferGraph p k).edgeSet.ncard := by
  exact (Set.ncard_pos (s := (transferGraph p k).edgeSet)).mpr ⟨s(transferRow p k, transferRoots p k ⟨0, hp⟩),
    by simpa using transfer_star p k ⟨0, hp⟩⟩

end ProfileTemplates

/-- The one grouped-root template required by the entropy-face construction. -/
theorem exists_profile_template (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    ∃ n, ∃ H : SimpleGraph (Fin n), ∃ r : (Fin p × Fin k) ↪ Fin n, ∃ z : Fin n,
      EndomorphismRigid H ∧ VertexConnectedAtLeast H k ∧
      H.IsIndepSet (Set.range r) ∧ z ∉ Set.range r ∧
      (∀ i, H.Adj z (r (i, ⟨0, hk⟩))) ∧ 0 < H.edgeSet.ncard :=
  ⟨ProfileTemplates.groupedOrder p k, ProfileTemplates.groupedGraph p k,
    ProfileTemplates.groupedRoots p k, ProfileTemplates.groupedRow p k,
    ProfileTemplates.groupedGraph_rigid p k, ProfileTemplates.groupedGraph_vertexConnected p k,
    ProfileTemplates.groupedRoots_independent p k, ProfileTemplates.groupedRow_not_root p k,
    ProfileTemplates.grouped_star p k hk, ProfileTemplates.grouped_edges_pos p k hp hk⟩

/-- The one single-root/anchor template shared by all transfer outputs. -/
theorem exists_transfer_template (p k : ℕ) (hp : 0 < p) :
    ∃ n, ∃ H : SimpleGraph (Fin n), ∃ r : Fin p ↪ Fin n, ∃ a : Fin k ↪ Fin n, ∃ z : Fin n,
      EndomorphismRigid H ∧ VertexConnectedAtLeast H k ∧
      H.IsIndepSet (Set.range r ∪ Set.range a) ∧
      Disjoint (Set.range r) (Set.range a) ∧ z ∉ Set.range r ∪ Set.range a ∧
      (∀ i, H.Adj z (r i)) ∧ (Set.range a).ncard = k ∧ 0 < H.edgeSet.ncard :=
  ⟨ProfileTemplates.transferOrder p k, ProfileTemplates.transferGraph p k,
    ProfileTemplates.transferRoots p k, ProfileTemplates.transferAnchors p k,
    ProfileTemplates.transferRow p k, ProfileTemplates.transferGraph_rigid p k,
    ProfileTemplates.transferGraph_vertexConnected p k, ProfileTemplates.transfer_roots_anchors_independent p k,
    ProfileTemplates.transfer_roots_anchors_disjoint p k, ProfileTemplates.transferRow_not_roots_or_anchors p k,
    ProfileTemplates.transfer_star p k, ProfileTemplates.transfer_anchorSet_ncard p k,
    ProfileTemplates.transfer_edges_pos p k hp⟩

end EntropyConesInGraphHomomorphismProfiles

