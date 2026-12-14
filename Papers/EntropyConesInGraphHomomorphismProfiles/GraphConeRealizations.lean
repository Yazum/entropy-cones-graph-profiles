import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileRelabeling
import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostLimits
import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostRootGroups
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphConeUpperFaces
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphDensityConstraint

/-! # Reverse realization of the entropy faces by ordinary finite hosts -/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} [Fintype I]

/-- The mass coordinate of the zero section of the density face. -/
def entropyTheta : (Finset I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : I, (LinearMap.proj i).comp lastIncrementMap

@[simp] theorem entropyTheta_apply (x : Finset I → ℝ) :
    entropyTheta x = ∑ i, (x Finset.univ - x (Finset.univ.erase i)) := by
  simp [entropyTheta]

private theorem flatProfile_scaled_tendsto {y : ℕ → (ProfileIndex I → ℝ)}
    {L : ℕ → ℝ} {d : ℝ} {q : NonemptySubset I → ℝ}
    (hy : ∀ n, flatProfile (profileBase (y n), profileQ (y n)) = y n)
    (hd : Tendsto (fun n => profileBase (y n) / L n) atTop (𝓝 d))
    (hq : ∀ A, Tendsto (fun n => profileQ (y n) A / L n) atTop (𝓝 (q A))) :
    Tendsto (fun n => (L n)⁻¹ • y n) atTop (𝓝 (flatProfile (d, q))) := by
  have hp := hd.prodMk_nhds (tendsto_pi_nhds.mpr hq)
  have hh := flatProfile.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hp
  convert hh using 1
  funext n
  calc
    (L n)⁻¹ • y n = flatProfile ((L n)⁻¹ • (profileBase (y n), profileQ (y n))) := by
      rw [map_smul, hy n]
    _ = flatProfile (profileBase (y n) / L n, fun A => profileQ (y n) A / L n) := by
      congr 1
      ext <;> simp [div_eq_mul_inv, mul_comm]

namespace TableHost

variable {J : Type} [Fintype J] {k : ℕ}

instance vertexNonempty (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)
    [Nonempty (Fin c₀)] : Nonempty (Vertex T c₀ c d) :=
  ⟨Sum.inl (Classical.choice inferInstance, Classical.choice inferInstance)⟩

theorem homCount_graph_pos (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)
    [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph (Label I J)) : 0 < homCount H (graph T c₀ c d H) := by
  apply (homCount_pos_iff _ _).mpr
  exact ⟨homOfChoices T c₀ c d H (Classical.choice inferInstance)⟩

/-- All nonempty-subset coordinates and the total-count coordinate are attained
by a single sequence of actual unweighted simple hosts. -/
theorem countEntropyFace_realization (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) :
    flatProfile (h Finset.univ, restrictNonemptyLinear h) ∈ countEntropyFace H r := by
  obtain ⟨T, L, _hused, hpos, _htop, hd, hq⟩ :=
    almostEntropic_exists_count_host_limits hh H hH hstar
  let y (n : ℕ) := countLogVector (profileGraph H r) (countGraph (T n) H)
  have hM (n : ℕ) : 0 < homCount H (countGraph (T n) H) :=
    homCount_graph_pos (T n) 1 (fun _ => 1) (fun _ => 1) H
  have hflat (n : ℕ) : flatProfile (profileBase (y n), profileQ (y n)) = y n := by
    apply flatProfile_reconstruct
    intro j
    have hj := profileMomentLogCount_countLogVector H r (countGraph (T n) H) (hM n) j
    rw [grouped_rootCommonMoment_eq_one (T n) 1 (fun _ => 1) (fun _ => 1)
      H hH hstar r hk ha hz, Real.log_one] at hj
    simpa only [profileMomentLogCount, LinearMap.neg_apply, neg_eq_zero] using hj
  have ht : Tendsto (fun n => (L n)⁻¹ • y n) atTop
      (𝓝 (flatProfile (h Finset.univ, restrictNonemptyLinear h))) := by
    apply flatProfile_scaled_tendsto hflat hd
    intro A
    simpa only [y, profileQ_countLogVector H r _ (hM _),
      rootGroupSet_eq_selected r hk ha hz] using hq A.1 (passiveSelected r A.1)
  have hc : flatProfile (h Finset.univ, restrictNonemptyLinear h) ∈
      countLogCone (profileGraph H r) := by
    apply (countLogCone (profileGraph H r)).isClosed.mem_of_tendsto ht
    exact Eventually.of_forall fun n => (countLogCone (profileGraph H r)).smul_mem
      (countLogVector_mem_cone _ _ ((profileGraph_positive_iff H r _).mpr (hM n)))
      (inv_nonneg.mpr (hpos n).le)
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp [countProfileU]
  · simp [countProfileV]
  · rw [countProfileSlack_apply, profileBase_flat, profileQ_flat,
      extend_restrict_normalized h (almostEntropic_empty hh), sub_self]


/-- The representation with a tight entropy vector has exactly the zero-section mass. -/
theorem entropyTheta_tight_representation (h : Finset I → ℝ) (b : I → ℝ)
    (ht : lastIncrementMap h = 0) :
    entropyTheta (modularMap b + totalCorrelationMap h) = ∑ i, (h {i} + b i) := by
  have he : lastIncrementMap (modularMap b + totalCorrelationMap h) = b + singletonMap h := by
    change lastIncrementMap (modularMap b + (modularMap (singletonMap h) - h)) = _
    rw [map_add, map_sub, lastIncrement_modular, lastIncrement_modular, ht, sub_zero]
  rw [entropyTheta_apply]
  change (∑ i, lastIncrementMap (modularMap b + totalCorrelationMap h) i) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

/-- The common flat profile of the padded table hosts has the represented
relative-entropy coordinates at the same scale. -/
theorem densityFlatFace_tight_representation (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (htight : lastIncrementMap h = 0)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    flatProfile (entropyTheta (modularMap b + totalCorrelationMap h),
      restrictNonemptyLinear (modularMap b + totalCorrelationMap h)) ∈ densityFlatFace H r := by
  obtain ⟨T, L, hpos, _htop, hd, hq⟩ :=
    almostEntropic_exists_density_host_limits hh b hb H hH hstar
  let y (n : ℕ) := densityLogVector (profileGraph H r) (canonicalDensityHost (T n) H)
  have hM (n : ℕ) : 0 < homCount H (canonicalDensityHost (T n) H) :=
    homCount_graph_pos (T n) _ _ _ H
  have hflat (n : ℕ) : flatProfile (profileBase (y n), profileQ (y n)) = y n := by
    apply flatProfile_reconstruct
    intro j
    rw [profileMomentLogDensity_densityLogVector H r _ (hM n)]
    rw [grouped_rootCommonMoment_eq_one (T n) _ _ _ H hH hstar r hk ha hz, Real.log_one]
  have ht : Tendsto (fun n => (L n)⁻¹ • y n) atTop
      (𝓝 (flatProfile (entropyTheta (modularMap b + totalCorrelationMap h),
        restrictNonemptyLinear (modularMap b + totalCorrelationMap h)))) := by
    apply flatProfile_scaled_tendsto hflat
    · simpa only [entropyTheta_tight_representation h b htight] using hd
    · intro A
      have he : (∑ i : A.1, (h {i.1} + b i.1)) - h A.1 =
          (modularMap b + totalCorrelationMap h) A.1 := by
        rw [show (∑ i : A.1, (h {i.1} + b i.1)) =
          ∑ i ∈ A.1, (h {i} + b i) from Finset.sum_coe_sort A.1 (fun i : I => h {i} + b i)]
        simp only [Finset.sum_add_distrib, Pi.add_apply,
          modularMap_apply, totalCorrelationMap_apply]
        ring
      simpa only [y, profileQ_densityLogVector H r _ (hM _),
        rootGroupSet_eq_selected r hk ha hz, he] using hq A.1 (passiveSelected r A.1)
  have hc : flatProfile (entropyTheta (modularMap b + totalCorrelationMap h),
      restrictNonemptyLinear (modularMap b + totalCorrelationMap h)) ∈
      densityLogCone (profileGraph H r) := by
    apply (densityLogCone (profileGraph H r)).isClosed.mem_of_tendsto ht
    exact Eventually.of_forall fun n => (densityLogCone (profileGraph H r)).smul_mem
      (densityLogVector_mem_cone _ _ ((profileGraph_positive_iff H r _).mpr (hM n)))
      (inv_nonneg.mpr (hpos n).le)
  exact ⟨hc, by simp [densityProfileU], by simp [densityProfileV]⟩

/-- The only external parameter here is tight-part preservation. The tables,
ordinary hosts and all their limiting coordinates were proved locally. -/
theorem densityFlatFace_zeroSection_realization (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) {x : Finset I → ℝ}
    (hx : x ∈ relativeEntropyCone) :
    flatProfile (entropyTheta x, restrictNonemptyLinear x) ∈ densityFlatFace H r ∧
      profileEll (flatProfile (entropyTheta x, restrictNonemptyLinear x)) = 0 := by
  have hx0 := relativeEntropyCone_normalized hx
  obtain ⟨b, hb, h, hh, rfl⟩ := hx
  refine ⟨?_, ?_⟩
  · simpa only [totalCorrelation_tightPart] using
      densityFlatFace_tight_representation H hH hstar r hk ha hz
        (hMC h hh) (lastIncrement_tightPart h) b hb
  · rw [profileEll_apply, profileBase_flat]
    have he : profileQExtended
        (flatProfile (entropyTheta (modularMap b + totalCorrelationMap h),
          restrictNonemptyLinear (modularMap b + totalCorrelationMap h))) =
        modularMap b + totalCorrelationMap h := by
      change extendNonemptyLinear (profileQ (flatProfile _)) = _
      rw [profileQ_flat, extend_restrict_normalized _ hx0]
    rw [he, entropyTheta_apply, sub_self]
end TableHost

variable {V : Type} [Fintype V] {k : ℕ}

/-- The count inverse for the original template and its original root embedding.
The relabeling changes none of the observed graphs up to graph isomorphism. -/
theorem countEntropyFace_realization (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (z : V) (hz : z ∉ Set.range r)
    (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) :
    flatProfile (h Finset.univ, restrictNonemptyLinear h) ∈ countEntropyFace H r := by
  let a := TableHost.activeGroupEmbedding r hk
  have hz' : z ∉ Set.range a := TableHost.row_not_active r hk z hz
  let H' := TableHost.relabeledTemplate H a z hz'
  let r' := TableHost.canonicalGroupEmbedding r hk z hz
  have ht := TableHost.countEntropyFace_realization H'
    (TableHost.relabeledTemplate_rigid H hH a z hz')
    (TableHost.relabeledTemplate_star H a z hz' hstar) r' hk
    (TableHost.canonicalGroupEmbedding_active r hk z hz)
    (TableHost.canonicalGroupEmbedding_not_row r hk z hz) hh
  have he := countLogCone_profile_relabel (TableHost.templateIso H a z hz').symm r
  change countLogCone (profileGraph H r) = countLogCone (profileGraph H' r') at he
  exact ⟨he ▸ ht.1, ht.2⟩

/-- The density zero-section inverse for the unchanged original template. -/
theorem densityFlatFace_zeroSection_realization (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (r : (I × Fin k) ↪ V) (hk : 0 < k) (z : V) (hz : z ∉ Set.range r)
    (hstar : ∀ i, H.Adj z (r (i, ⟨0, hk⟩))) {x : Finset I → ℝ}
    (hx : x ∈ relativeEntropyCone) :
    flatProfile (entropyTheta x, restrictNonemptyLinear x) ∈ densityFlatFace H r ∧
      profileEll (flatProfile (entropyTheta x, restrictNonemptyLinear x)) = 0 := by
  let a := TableHost.activeGroupEmbedding r hk
  have hz' : z ∉ Set.range a := TableHost.row_not_active r hk z hz
  let H' := TableHost.relabeledTemplate H a z hz'
  let r' := TableHost.canonicalGroupEmbedding r hk z hz
  have ht := TableHost.densityFlatFace_zeroSection_realization hMC H'
    (TableHost.relabeledTemplate_rigid H hH a z hz')
    (TableHost.relabeledTemplate_star H a z hz' hstar) r' hk
    (TableHost.canonicalGroupEmbedding_active r hk z hz)
    (TableHost.canonicalGroupEmbedding_not_row r hk z hz) hx
  have he := densityLogCone_profile_relabel (TableHost.templateIso H a z hz').symm r
  change densityLogCone (profileGraph H r) = densityLogCone (profileGraph H' r') at he
  exact ⟨⟨he ▸ ht.1.1, ht.1.2⟩, ht.2⟩

#print axioms TableHost.countEntropyFace_realization
#print axioms TableHost.densityFlatFace_zeroSection_realization
#print axioms countEntropyFace_realization
#print axioms densityFlatFace_zeroSection_realization

end
end EntropyConesInGraphHomomorphismProfiles




