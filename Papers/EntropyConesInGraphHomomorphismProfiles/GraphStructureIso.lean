import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateTransferStructure

/-! # Transporting the transfer graph's structural certificates along isomorphisms -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {V W U : Type*} {H : SimpleGraph V} {G : SimpleGraph W}

def inducedGraphIso (e : H ≃g G) (s : Set V) (t : Set W)
    (hst : ∀ v, v ∈ s ↔ e v ∈ t) : H.induce s ≃g G.induce t where
  toEquiv := e.toEquiv.subtypeEquiv hst
  map_rel_iff' := by
    intro u v
    exact e.map_adj_iff

def deletedGraphIso (e : H ≃g G) (s : Finset V) :
    H.induce (s : Set V)ᶜ ≃g G.induce (s.map e.toEquiv.toEmbedding : Set W)ᶜ :=
  inducedGraphIso e _ _ (by intro v; simp)

theorem VertexConnectedAtLeast.iso {k : ℕ} (h : VertexConnectedAtLeast H k)
    (e : H ≃g G) : VertexConnectedAtLeast G k := by
  intro t ht
  let s := t.map e.symm.toEquiv.toEmbedding
  have hs : s.card < k := by simpa [s] using ht
  let ei : H.induce (s : Set V)ᶜ ≃g G.induce (t : Set W)ᶜ :=
    inducedGraphIso e _ _ (by
      intro v
      change (v ∉ t.map e.symm.toEquiv.toEmbedding) ↔ e v ∉ t
      rw [Finset.mem_map_equiv]
      rfl)
  exact (ei.connected_iff).mp (h s hs)

theorem vertexConnectedAtLeast_iso_iff (e : H ≃g G) (k : ℕ) :
    VertexConnectedAtLeast H k ↔ VertexConnectedAtLeast G k :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

theorem VertexCut.iso {s : Finset V} (h : VertexCut H s) (e : H ≃g G) :
    VertexCut G (s.map e.toEquiv.toEmbedding) := by
  obtain ⟨u, v, huv⟩ := h
  let ei := deletedGraphIso e s
  refine ⟨ei u, ei v, ?_⟩
  intro hh
  exact huv ((SimpleGraph.Iso.reachable_iff (φ := ei)).mp hh)

theorem VertexConnectivityExactly.iso {k : ℕ} (h : VertexConnectivityExactly H k)
    (e : H ≃g G) : VertexConnectivityExactly G k := by
  obtain ⟨hl, s, hs, hcut⟩ := h
  refine ⟨hl.iso e, s.map e.toEquiv.toEmbedding, ?_, hcut.iso e⟩
  simpa using hs

theorem vertexConnectivityExactly_iso_iff (e : H ≃g G) (k : ℕ) :
    VertexConnectivityExactly H k ↔ VertexConnectivityExactly G k :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

def CoreRetract.iso {K : SimpleGraph U} (c : CoreRetract K H) (e : H ≃g G) :
    CoreRetract K G where
  inclusion := c.inclusion.trans e.toEmbedding
  retraction := c.retraction.comp e.symm.toHom
  retraction_inclusion := by
    ext v
    change c.retraction (e.symm (e (c.inclusion v))) = v
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun c.retraction_inclusion v
  core := c.core

/-- The cardinality of the actual cut and the order bound on every surviving
component are both invariant under graph relabeling. -/
theorem cut_component_bound_iso (e : H ≃g G) (k M : ℕ)
    (h : ∃ s : Finset V, s.card = k ∧
      ∀ C : (H.induce (s : Set V)ᶜ).ConnectedComponent, C.supp.ncard ≤ M) :
    ∃ t : Finset W, t.card = k ∧
      ∀ C : (G.induce (t : Set W)ᶜ).ConnectedComponent, C.supp.ncard ≤ M := by
  obtain ⟨s, hs, hC⟩ := h
  refine ⟨s.map e.toEquiv.toEmbedding, by simpa using hs, ?_⟩
  intro C
  let ei := deletedGraphIso e s
  let D := ei.symm.connectedComponentEquiv C
  have hcard : C.supp.ncard = D.supp.ncard :=
    Set.ncard_congr' (SimpleGraph.ConnectedComponent.isoEquivSupp ei.symm C)
  rw [hcard]
  exact hC D

end

#print axioms VertexConnectivityExactly.iso
#print axioms CoreRetract.iso
#print axioms cut_component_bound_iso

end EntropyConesInGraphHomomorphismProfiles


