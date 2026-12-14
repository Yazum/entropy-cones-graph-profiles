import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledGraphForward
import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledGraphUnanchored
import Papers.EntropyConesInGraphHomomorphismProfiles.TableComparisonFailure
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableStrictReverse
import Papers.EntropyConesInGraphHomomorphismProfiles.OriginalTableMoments

/-!
# Relative inequalities and actual compiled graph comparisons

The reverse direction uses one actual quasi-uniform table throughout. Its
canonical labels are transported to the original template before the anchored
comparison is formed. The final witness is an ordinary finite simple graph.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

set_option maxHeartbeats 500000

variable {p : ℕ} {V : Type} [Fintype V]

private theorem strict_block_moments_of_flat_profile {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph V) (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ)
    (G : SimpleGraph W) (hM : 0 < homCount H G)
    (hB : ∀ j : Fin 2, TemplateGluing.rootCommonMoment H G
      (fun S : NonemptySubset (Fin p) => singleRootSet r S.val) (j.val + 1) = 1)
    (hdot : 0 < coordinateDot (fun S => (g S : ℝ))
      (fun S => Real.log (TemplateGluing.rootSecondMoment H G (singleRootSet r S.val)))) :
    (∏ b, TemplateGluing.rootNormalizedMoment H
      (AnchoredTemplateGluing.withSparesInterfaces (profileBlockInterfaces r
        (RationalMonomial.rightMultiplicity (comparisonCoefficients g))) b) G) <
    ∏ b, TemplateGluing.rootNormalizedMoment H
      (AnchoredTemplateGluing.withSparesInterfaces (profileBlockInterfaces r
        (RationalMonomial.leftMultiplicity (comparisonCoefficients g))) b) G := by
  apply (strict_profile_comparison_iff_block_moments H r g G hM).mp
  apply (strict_comparison_homDensity_iff g H (singleRootGrouping r) G hM).mpr
  let y := densityLogVector (profileGraph H (singleRootGrouping r)) G
  have hlogs : ∀ j : Fin 2, profileMomentLogDensity j y = 0 := by
    intro j
    rw [profileMomentLogDensity_densityLogVector H (singleRootGrouping r) G hM]
    simp_rw [rootGroupSet_singleRootGrouping]
    rw [hB, Real.log_one]
  have hpen := (profilePenalties_zero_iff profileMomentLogDensity y).mpr hlogs
  have hQ : profileQ y =
      fun S => Real.log (TemplateGluing.rootSecondMoment H G (singleRootSet r S.val)) := by
    funext S
    rw [profileQ_densityLogVector H (singleRootGrouping r) G hM,
      rootGroupSet_singleRootGrouping]
  change densityComparisonFunctional (fun S => (g S : ℝ)) y < 0
  rw [densityComparisonFunctional_apply, hpen.1, hpen.2, hQ]
  simpa only [mul_zero, add_zero, zero_sub, neg_lt_zero] using hdot

namespace TableHost

/-- A positive table pairing gives a strict comparison in the same actual
finite host, with the original template and the original anchors. -/
theorem compiledGraph_strict_of_table
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (A : Set V) (r : Fin p ↪ V) (z : V) (hz : z ∉ Set.range r)
    (hzA : z ∉ A) (hRA : Disjoint (Set.range r) A)
    (hstar : ∀ i, H.Adj z (r i)) (g : NonemptySubset (Fin p) → ℚ)
    (T : QuasiUniformTable (Fin p))
    (hdot : 0 < coordinateDot (fun S => (g S : ℝ))
      (tableRelativeCoordinates T (relabeledTemplate H r z hz))) :
    homDensity (compiledRightGraph H A r g)
        (originalDensityHost T (commonTypeSize T) H r z hz) <
      homDensity (compiledLeftGraph H A r g)
        (originalDensityHost T (commonTypeSize T) H r z hz) := by
  letI : Nonempty (Vertex T (commonTypeSize T / T.rows.card)
      (fun i => commonTypeSize T / Fintype.card (T.alphabet i))
      (fun _ : OtherVertex r z hz => commonTypeSize T)) :=
    ⟨Sum.inl (Classical.arbitrary _, Classical.arbitrary _)⟩
  have hM := originalCanonical_homCount_pos T H r z hz
  have hB (j : Fin 2) : TemplateGluing.rootCommonMoment H
      (originalDensityHost T (commonTypeSize T) H r z hz)
      (fun S : NonemptySubset (Fin p) => singleRootSet r S.val) (j.val + 1) = 1 :=
    by
      simpa only [originalActiveSet, singleRootSet] using
        originalDensity_commonMoment T H r z hz hH hstar
          (fun S : NonemptySubset (Fin p) => S.val) (j.val + 1)
  have hQ : (fun S : NonemptySubset (Fin p) => Real.log (TemplateGluing.rootSecondMoment H
      (originalDensityHost T (commonTypeSize T) H r z hz) (singleRootSet r S.val))) =
      tableRelativeCoordinates T (relabeledTemplate H r z hz) := by
    funext S
    simpa only [originalActiveSet, singleRootSet, tableRelativeCoordinates] using
      congrArg Real.log (originalDensity_rootSecondMoment T H r z hz S.val)
  have hlt := strict_block_moments_of_flat_profile H r g _ hM hB (by simpa only [hQ] using hdot)
  apply originalDensityHost_strict_of_moments T r z hz A hzA hRA
    (commonTypeSize T) (commonTypeSize_pos T) (rows_card_dvd_commonTypeSize T)
    (alphabet_card_dvd_commonTypeSize T) H hH hstar
    (AnchoredTemplateGluing.withSparesInterfaces (profileBlockInterfaces r
      (RationalMonomial.rightMultiplicity (comparisonCoefficients g))))
    (AnchoredTemplateGluing.withSparesInterfaces (profileBlockInterfaces r
      (RationalMonomial.leftMultiplicity (comparisonCoefficients g))))
  · intro b j
    cases b with
    | inl b => exact profileBlockInterfaces_disjoint A r _ hRA b j
    | inr b => exact j.elim
  · intro b j
    cases b with
    | inl b => exact profileBlockInterfaces_disjoint A r _ hRA b j
    | inr b => exact j.elim
  · rw [AnchoredTemplateGluing.total_copies_withSpares,
      AnchoredTemplateGluing.total_copies_withSpares, compiled_raw_copy_balance]
  · exact hlt

end TableHost

/-- Failure of the relative inequality has a strict ordinary finite witness.
This direction uses the definition of the relative cone and no tight/modular input. -/
theorem compiledGraph_strict_finite_witness_of_invalid
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (A : Set V) (r : Fin p ↪ V) (z : V) (hz : z ∉ Set.range r)
    (hzA : z ∉ A) (hRA : Disjoint (Set.range r) A)
    (hstar : ∀ i, H.Adj z (r i)) (g : NonemptySubset (Fin p) → ℚ)
    (hg : ¬ ValidRelativeInequality (fun S => (g S : ℝ))) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin (n + 1)),
      homDensity (compiledRightGraph H A r g) G <
        homDensity (compiledLeftGraph H A r g) G := by
  obtain ⟨T, hT⟩ := TableHost.exists_table_positive_of_invalid
    (TableHost.relabeledTemplate H r z hz) (TableHost.relabeledTemplate_rigid H hH r z hz)
    (TableHost.relabeledTemplate_star H r z hz hstar) (fun S => (g S : ℝ)) hg
  let W := TableHost.Vertex T (TableHost.commonTypeSize T / T.rows.card)
    (fun i => TableHost.commonTypeSize T / Fintype.card (T.alphabet i))
    (fun _ : TableHost.OtherVertex r z hz => TableHost.commonTypeSize T)
  letI : Nonempty W := ⟨Sum.inl (Classical.arbitrary _, Classical.arbitrary _)⟩
  let G := TableHost.originalDensityHost T (TableHost.commonTypeSize T) H r z hz
  have hlt := TableHost.compiledGraph_strict_of_table H hH A r z hz hzA hRA hstar g T hT
  let n := Fintype.card W - 1
  have hn : Fintype.card W = n + 1 := by
    have hc : 0 < Fintype.card W := Fintype.card_pos
    dsimp [n]
    omega
  let e : W ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let G' := G.comap e.symm.toEmbedding
  let eg : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  refine ⟨n, G', ?_⟩
  rw [homDensity_host_iso _ G' G eg, homDensity_host_iso _ G' G eg]
  exact hlt

omit [Fintype V] in
private theorem compiledVertex_nonempty_of_nonanchor
    (A : Set V) (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ)
    (z : V) (hzA : z ∉ A) : Nonempty (CompiledVertex A r n) :=
  ⟨Sum.inr ⟨Sum.inr 0, ⟨Sum.inl z, hzA⟩⟩⟩

/-- Every finite host is quantified, including empty hosts and hosts with no
homomorphism from the template. Only the forward direction uses tight/modular preservation. -/
theorem compiledGraph_finite_comparison_iff_relative
    (hMC : TightPartPreservesAlmostEntropic (Fin p)) (hp : 0 < p)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (A : Set V) (r : Fin p ↪ V) (z : V) (hz : z ∉ Set.range r)
    (hzA : z ∉ A) (hRA : Disjoint (Set.range r) A)
    (hstar : ∀ i, H.Adj z (r i)) (g : NonemptySubset (Fin p) → ℚ) :
    (∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      homDensity (compiledLeftGraph H A r g) G ≤
        homDensity (compiledRightGraph H A r g) G) ↔
      ValidRelativeInequality (fun S => (g S : ℝ)) := by
  constructor
  · intro hall
    by_contra hg
    obtain ⟨n, G, hlt⟩ :=
      compiledGraph_strict_finite_witness_of_invalid H hH A r z hz hzA hRA hstar g hg
    exact (not_lt_of_ge (hall (Fin (n + 1)) G)) hlt
  · intro hg W _ G
    cases isEmpty_or_nonempty W with
    | inl hW =>
      letI := hW
      letI := compiledVertex_nonempty_of_nonanchor A r
        (RationalMonomial.leftMultiplicity (comparisonCoefficients g)) z hzA
      letI := compiledVertex_nonempty_of_nonanchor A r
        (RationalMonomial.rightMultiplicity (comparisonCoefficients g)) z hzA
      simp only [homDensity_empty_host, le_refl]
    | inr hW =>
      letI := hW
      exact compiledGraph_le_of_validRelativeInequality hMC hp H A r g G hRA hg

#print axioms TableHost.compiledGraph_strict_of_table
#print axioms compiledGraph_strict_finite_witness_of_invalid
#print axioms compiledGraph_finite_comparison_iff_relative

end
end EntropyConesInGraphHomomorphismProfiles




