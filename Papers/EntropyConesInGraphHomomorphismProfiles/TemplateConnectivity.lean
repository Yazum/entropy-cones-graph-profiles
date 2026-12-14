import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateGluing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Connectivity of template gluings

The deletion formulation uses finite sets of distinct vertices. A cut is required
to leave two vertices in different connected components; deleting every vertex
does not count as a cut.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {V W I : Type*}

/-- Deleting fewer than `k` distinct vertices leaves a connected graph. -/
def VertexConnectedAtLeast (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.card < k → (H.induce (s : Set V)ᶜ).Connected

/-- A vertex cut leaves at least two surviving connected components. -/
def VertexCut (H : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ u v : ↥((s : Set V)ᶜ), ¬(H.induce (s : Set V)ᶜ).Reachable u v

/-- Exact vertex connectivity, with a genuine cut of the prescribed size. -/
def VertexConnectivityExactly (H : SimpleGraph V) (k : ℕ) : Prop :=
  VertexConnectedAtLeast H k ∧ ∃ s : Finset V, s.card = k ∧ VertexCut H s

theorem vertexCut_iff_not_preconnected (H : SimpleGraph V) (s : Finset V) :
    VertexCut H s ↔ ¬(H.induce (s : Set V)ᶜ).Preconnected := by
  simp only [VertexCut, SimpleGraph.Preconnected, not_forall]

theorem vertexCut_iff_nontrivial_components (H : SimpleGraph V) (s : Finset V) :
    VertexCut H s ↔ Nontrivial (H.induce (s : Set V)ᶜ).ConnectedComponent := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨⟨_, _, fun h => huv (SimpleGraph.ConnectedComponent.exact h)⟩⟩
  · intro h
    obtain ⟨c, d, hcd⟩ := nontrivial_iff.mp h
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    obtain ⟨v, rfl⟩ := Quot.exists_rep d
    exact ⟨u, v, fun huv => hcd (SimpleGraph.ConnectedComponent.sound huv)⟩

theorem VertexConnectedAtLeast.connected {H : SimpleGraph V} {k : ℕ}
    (hH : VertexConnectedAtLeast H k) (hk : 0 < k) : H.Connected := by
  have h : (H.induce ((∅ : Finset V) : Set V)ᶜ).Connected := hH ∅ (by simpa using hk)
  exact h.map (SimpleGraph.Embedding.induce _).toHom
    (by intro v; exact ⟨⟨v, by simp⟩, rfl⟩)

theorem VertexConnectivityExactly.not_succ {H : SimpleGraph V} {k : ℕ}
    (hH : VertexConnectivityExactly H k) : ¬VertexConnectedAtLeast H (k + 1) := by
  obtain ⟨_, s, hs, u, v, huv⟩ := hH
  intro h
  exact huv ((h s (by omega)).preconnected u v)

section DeletedEmbedding

variable [Fintype V]

/-- The deleted vertices seen inside an embedded copy. -/
noncomputable def deletedPreimage (e : V ↪ W) (s : Finset W) : Finset V :=
  Finset.univ.filter (fun v => e v ∈ s)

@[simp] theorem mem_deletedPreimage (e : V ↪ W) (s : Finset W) (v : V) :
    v ∈ deletedPreimage e s ↔ e v ∈ s := by simp [deletedPreimage]

theorem card_deletedPreimage_le (e : V ↪ W) (s : Finset W) :
    (deletedPreimage e s).card ≤ s.card :=
  Finset.card_le_card_of_injOn e
    (by intro v hv; exact (mem_deletedPreimage e s v).mp hv) e.injective.injOn

/-- A copy embedding restricts to a homomorphism after deleting vertices. -/
noncomputable def deletedHom {H : SimpleGraph V} {G : SimpleGraph W}
    (e : H ↪g G) (s : Finset W) :
    H.induce (deletedPreimage e.toEmbedding s : Set V)ᶜ →g G.induce (s : Set W)ᶜ :=
  SimpleGraph.induceHom e.toHom (by
    intro v hv
    simpa only [Set.mem_compl_iff, Finset.mem_coe, mem_deletedPreimage] using hv)

theorem reachable_copy_after_delete {H : SimpleGraph V} {G : SimpleGraph W}
    {k : ℕ} (hH : VertexConnectedAtLeast H k) (e : H ↪g G)
    (s : Finset W) (hs : s.card < k) (u v : V)
    (hu : e u ∉ s) (hv : e v ∉ s) :
    (G.induce (s : Set W)ᶜ).Reachable ⟨e u, hu⟩ ⟨e v, hv⟩ := by
  have hc := hH (deletedPreimage e.toEmbedding s)
    ((card_deletedPreimage_le e.toEmbedding s).trans_lt hs)
  exact (hc.preconnected
    ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩).map (deletedHom e s)

end DeletedEmbedding

namespace TemplateGluing

variable [Fintype V]

/-- The template's deletion connectivity survives gluing along sufficiently
large interfaces, which may differ between attached copies. -/
theorem vertexConnectedAtLeast (H : SimpleGraph V) (S : I → Set V) (k : ℕ)
    (hH : VertexConnectedAtLeast H k) (hS : ∀ i, k ≤ (S i).ncard) :
    VertexConnectedAtLeast (graph H S) k := by
  intro s hs
  have hc := hH (deletedPreimage (copyVertex S none) s)
    ((card_deletedPreimage_le (copyVertex S none) s).trans_lt hs)
  obtain ⟨u, hu⟩ := hc.nonempty
  have hu' : copy H S none u ∉ s := by simpa using hu
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨copy H S none u, hu'⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨j, v, rfl⟩ := exists_copy_vertex S x
  cases j with
  | none =>
    exact reachable_copy_after_delete hH (copy H S none) s hs u v hu' hx
  | some i =>
    have hcard : (deletedPreimage (copyVertex S none) s).card < (S i).toFinset.card := by
      simpa only [Set.ncard_eq_toFinset_card'] using
        ((card_deletedPreimage_le (copyVertex S none) s).trans_lt hs).trans_le (hS i)
    obtain ⟨a, ha, has⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have haS : a ∈ S i := by simpa using ha
    have ha0 : copy H S none a ∉ s := by simpa using has
    have heq : copy H S (some i) a = copy H S none a := by
      exact copyVertex_some_of_mem S i a haS
    have hai : copy H S (some i) a ∉ s := heq ▸ ha0
    have hfirst := reachable_copy_after_delete hH (copy H S none) s hs u a hu' ha0
    have hsecond := reachable_copy_after_delete hH (copy H S (some i)) s hs a v hai hx
    exact hfirst.trans (by simpa only [heq] using hsecond)

end TemplateGluing

end EntropyConesInGraphHomomorphismProfiles

