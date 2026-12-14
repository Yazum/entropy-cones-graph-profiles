import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileGraphs

/-! # Relabeling a template and all its rooted profile graphs -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

namespace TemplateGluing

variable {V W J : Type*}

def relabelVertex (e : V ≃ W) (S : J → Set V) (T : J → Set W)
    (h : ∀ j v, v ∈ S j ↔ e v ∈ T j) : Vertex S ≃ Vertex T :=
  Equiv.sumCongr e (Equiv.sigmaCongrRight fun j => e.subtypeEquiv (fun v => not_congr (h j v)))

@[simp] theorem relabelVertex_copy (e : V ≃ W) (S : J → Set V) (T : J → Set W)
    (h : ∀ j v, v ∈ S j ↔ e v ∈ T j) (j : Option J) (v : V) :
    relabelVertex e S T h (copyVertex S j v) = copyVertex T j (e v) := by
  cases j with
  | none => rfl
  | some j =>
    by_cases hv : v ∈ S j
    · rw [copyVertex_some_of_mem S j v hv,
        copyVertex_some_of_mem T j (e v) ((h j v).mp hv)]
      rfl
    · rw [copyVertex_some_of_notMem S j v hv,
        copyVertex_some_of_notMem T j (e v) (not_congr (h j v) |>.mp hv)]
      rfl

/-- A single template isomorphism acts on every copy of a genuine gluing. -/
def relabelIso {H : SimpleGraph V} {H' : SimpleGraph W} (e : H ≃g H')
    (S : J → Set V) (T : J → Set W)
    (h : ∀ j v, v ∈ S j ↔ e v ∈ T j) : graph H S ≃g graph H' T where
  toEquiv := relabelVertex e.toEquiv S T h
  map_rel_iff' := by
    intro x y
    constructor
    · intro hh
      obtain ⟨j, u, v, huv, hu, hv⟩ := (graph_adj H' T _ _).mp hh
      apply (graph_adj H S x y).mpr
      refine ⟨j, e.symm u, e.symm v, e.symm.toHom.map_adj huv, ?_, ?_⟩
      · apply (relabelVertex e.toEquiv S T h).injective
        rw [relabelVertex_copy]
        simpa using hu
      · apply (relabelVertex e.toEquiv S T h).injective
        rw [relabelVertex_copy]
        simpa using hv
    · intro hh
      obtain ⟨j, u, v, huv, rfl, rfl⟩ := (graph_adj H S x y).mp hh
      exact (graph_adj H' T _ _).mpr ⟨j, e u, e v, e.toHom.map_adj huv,
        (relabelVertex_copy e.toEquiv S T h j u).symm,
        (relabelVertex_copy e.toEquiv S T h j v).symm⟩

end TemplateGluing

variable {I V W : Type} {k : ℕ}

theorem rootGroupSet_relabel (e : V ≃ W) (r : (I × Fin k) ↪ V) (A : Finset I) (v : V) :
    v ∈ rootGroupSet r A ↔ e v ∈ rootGroupSet (r.trans e.toEmbedding) A := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, congrArg e hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, e.injective hq⟩

variable [Fintype I] [Fintype V] [Fintype W]

/-- The isomorphism covers H, every double graph, and both moment graphs. -/
def profileGraphIso {H : SimpleGraph V} {H' : SimpleGraph W} (e : H ≃g H')
    (r : (I × Fin k) ↪ V) (a : ProfileIndex I) :
    profileGraph H r a ≃g profileGraph H' (r.trans e.toEquiv.toEmbedding) a := by
  rcases a with _ | (A | j)
  · exact e
  · exact TemplateGluing.relabelIso e _ _ (fun _ v => rootGroupSet_relabel e.toEquiv r A.1 v)
  · exact TemplateGluing.relabelIso e _ _ (fun q v => rootGroupSet_relabel e.toEquiv r q.1.1 v)

omit [Fintype I] [Fintype V] [Fintype W] in
theorem countLogVector_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) {U : Type} (G : SimpleGraph U) :
    countLogVector (profileGraph H r) G =
      countLogVector (profileGraph H' (r.trans e.toEquiv.toEmbedding)) G := by
  funext a
  exact congrArg (fun n : ℕ => Real.log (n : ℝ))
    (homCount_source_iso _ _ G (profileGraphIso e r a))

omit [Fintype I] [Fintype V] [Fintype W] in
theorem densityLogVector_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) {U : Type} (G : SimpleGraph U) :
    densityLogVector (profileGraph H r) G =
      densityLogVector (profileGraph H' (r.trans e.toEquiv.toEmbedding)) G := by
  funext a
  exact congrArg (fun t : ℝ => -Real.log t)
    (homDensity_source_iso _ _ G (profileGraphIso e r a))

omit [Fintype I] [Fintype V] [Fintype W] in
theorem positiveProfile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) {U : Type} (G : SimpleGraph U) :
    PositiveProfile (profileGraph H r) G ↔
      PositiveProfile (profileGraph H' (r.trans e.toEquiv.toEmbedding)) G := by
  unfold PositiveProfile
  simp_rw [homCount_source_iso _ _ G (profileGraphIso e r _)]


omit [Fintype I] [Fintype V] [Fintype W] in
theorem countLogGenerators_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) :
    countLogGenerators (profileGraph H r) =
      countLogGenerators (profileGraph H' (r.trans e.toEquiv.toEmbedding)) := by
  unfold countLogGenerators
  simp_rw [positiveProfile_relabel e r, countLogVector_profile_relabel e r]

omit [Fintype I] [Fintype V] [Fintype W] in
theorem densityLogGenerators_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) :
    densityLogGenerators (profileGraph H r) =
      densityLogGenerators (profileGraph H' (r.trans e.toEquiv.toEmbedding)) := by
  unfold densityLogGenerators
  simp_rw [positiveProfile_relabel e r, densityLogVector_profile_relabel e r]

omit [Fintype V] [Fintype W] in
theorem countLogCone_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) :
    countLogCone (profileGraph H r) =
      countLogCone (profileGraph H' (r.trans e.toEquiv.toEmbedding)) := by
  unfold countLogCone
  rw [countLogGenerators_profile_relabel e r]

omit [Fintype V] [Fintype W] in
theorem densityLogCone_profile_relabel {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (r : (I × Fin k) ↪ V) :
    densityLogCone (profileGraph H r) =
      densityLogCone (profileGraph H' (r.trans e.toEquiv.toEmbedding)) := by
  unfold densityLogCone
  rw [densityLogGenerators_profile_relabel e r]
end

#print axioms profileGraphIso
#print axioms countLogVector_profile_relabel
#print axioms densityLogVector_profile_relabel

end EntropyConesInGraphHomomorphismProfiles

