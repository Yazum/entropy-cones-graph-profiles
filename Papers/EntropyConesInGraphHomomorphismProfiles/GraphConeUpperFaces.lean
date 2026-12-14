import Papers.EntropyConesInGraphHomomorphismProfiles.GraphCommonEvent
import Papers.EntropyConesInGraphHomomorphismProfiles.ConeBoxWitnesses
import Papers.EntropyConesInGraphHomomorphismProfiles.NonpolyhedralInput

/-! # Exposed graph faces and their entropy-cone upper bounds

This file proves exposure and containment. Equality with the asserted complete
faces additionally requires the ordinary-host realizations.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def countProfileSlack : (ProfileIndex I → ℝ) →ₗ[ℝ] ℝ :=
  profileBase - (LinearMap.proj Finset.univ).comp (extendNonemptyLinear.comp profileQ)

theorem countProfileSlack_apply (y : ProfileIndex I → ℝ) :
    countProfileSlack y = profileBase y - extendNonemptyLinear (profileQ y) Finset.univ := rfl

theorem countProfileSlack_nonneg {W : Type} [Fintype W]
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V) (G : SimpleGraph W)
    (hM : 0 < homCount H G) (hI : 0 < Fintype.card I) :
    0 ≤ countProfileSlack (countLogVector (profileGraph H r) G) := by
  have hN : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
    exact ⟨i, Finset.mem_univ i⟩
  let A : NonemptySubset I := ⟨Finset.univ, hN⟩
  have hle := TemplateGluing.homCount_le_gluing H (fun _ : Unit => rootGroupSet r A.1) G
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hle)
  change Real.log (homCount H G : ℝ) ≤
    Real.log (homCount (TemplateGluing.doubleGraph H (rootGroupSet r A.1)) G : ℝ) at hlog
  rw [countProfileSlack_apply]
  change 0 ≤ Real.log (homCount H G : ℝ) -
    extendNonemptyCoordinates (profileQ (countLogVector (profileGraph H r) G)) Finset.univ
  simp only [extendNonemptyCoordinates, dif_pos hN]
  change 0 ≤ Real.log (homCount H G : ℝ) -
    (2 * Real.log (homCount H G : ℝ) -
      Real.log (homCount (TemplateGluing.doubleGraph H (rootGroupSet r A.1)) G : ℝ))
  exact sub_nonneg.mpr (by linarith)

theorem densityLogCone_penalties_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) {y : ProfileIndex I → ℝ}
    (hy : y ∈ densityLogCone (profileGraph H r)) :
    0 ≤ densityProfileU y ∧ 0 ≤ densityProfileV y := by
  constructor
  · apply closedConicHull_nonneg _ densityProfileU.toContinuousLinearMap ?_ y hy
    rintro _ ⟨W, _, _, G, hG, rfl⟩
    exact (densityProfile_penalties_nonneg H r G
      ((profileGraph_positive_iff H r G).mp hG) hI).1
  · apply closedConicHull_nonneg _ densityProfileV.toContinuousLinearMap ?_ y hy
    rintro _ ⟨W, _, _, G, hG, rfl⟩
    exact (densityProfile_penalties_nonneg H r G
      ((profileGraph_positive_iff H r G).mp hG) hI).2

theorem countLogCone_penalties_nonneg (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) {y : ProfileIndex I → ℝ}
    (hy : y ∈ countLogCone (profileGraph H r)) :
    0 ≤ countProfileU y ∧ 0 ≤ countProfileV y ∧ 0 ≤ countProfileSlack y := by
  refine ⟨?_, ?_, ?_⟩
  · apply closedConicHull_nonneg _ countProfileU.toContinuousLinearMap ?_ y hy
    rintro _ ⟨W, _, _, G, hG, rfl⟩
    exact (countProfile_penalties_nonneg H r G
      ((profileGraph_positive_iff H r G).mp hG) hI).1
  · apply closedConicHull_nonneg _ countProfileV.toContinuousLinearMap ?_ y hy
    rintro _ ⟨W, _, _, G, hG, rfl⟩
    exact (countProfile_penalties_nonneg H r G
      ((profileGraph_positive_iff H r G).mp hG) hI).2
  · apply closedConicHull_nonneg _ countProfileSlack.toContinuousLinearMap ?_ y hy
    rintro _ ⟨W, _, _, G, hG, rfl⟩
    exact countProfileSlack_nonneg H r G ((profileGraph_positive_iff H r G).mp hG) hI

def densityFlatFace (H : SimpleGraph V) (r : (I × Fin k) ↪ V) :
    Set (ProfileIndex I → ℝ) :=
  {y | y ∈ densityLogCone (profileGraph H r) ∧ densityProfileU y = 0 ∧ densityProfileV y = 0}

def countEntropyFace (H : SimpleGraph V) (r : (I × Fin k) ↪ V) :
    Set (ProfileIndex I → ℝ) :=
  {y | y ∈ countLogCone (profileGraph H r) ∧ countProfileU y = 0 ∧
    countProfileV y = 0 ∧ countProfileSlack y = 0}

theorem densityFlatFace_exposed (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) :
    IsExposedConeFace (densityLogCone (profileGraph H r) : Set (ProfileIndex I → ℝ))
      (densityFlatFace H r) := by
  refine ⟨(densityProfileU + densityProfileV).toContinuousLinearMap, ?_, ?_⟩
  · intro y hy
    exact add_nonneg (densityLogCone_penalties_nonneg H r hI hy).1
      (densityLogCone_penalties_nonneg H r hI hy).2
  · ext y
    change (y ∈ densityLogCone (profileGraph H r) ∧ densityProfileU y = 0 ∧ densityProfileV y = 0) ↔
      y ∈ densityLogCone (profileGraph H r) ∧ densityProfileU y + densityProfileV y = 0
    constructor
    · rintro ⟨hy, hu, hv⟩
      exact ⟨hy, by rw [hu, hv, add_zero]⟩
    · rintro ⟨hy, hz⟩
      have hn := densityLogCone_penalties_nonneg H r hI hy
      exact ⟨hy, by linarith [hn.1, hn.2], by linarith [hn.1, hn.2]⟩

theorem countEntropyFace_exposed (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) :
    IsExposedConeFace (countLogCone (profileGraph H r) : Set (ProfileIndex I → ℝ))
      (countEntropyFace H r) := by
  refine ⟨(countProfileU + countProfileV + countProfileSlack).toContinuousLinearMap, ?_, ?_⟩
  · intro y hy
    have hn := countLogCone_penalties_nonneg H r hI hy
    exact add_nonneg (add_nonneg hn.1 hn.2.1) hn.2.2
  · ext y
    change (y ∈ countLogCone (profileGraph H r) ∧ countProfileU y = 0 ∧
      countProfileV y = 0 ∧ countProfileSlack y = 0) ↔
      y ∈ countLogCone (profileGraph H r) ∧ countProfileU y + countProfileV y + countProfileSlack y = 0
    constructor
    · rintro ⟨hy, hu, hv, hs⟩
      exact ⟨hy, by rw [hu, hv, hs]; ring⟩
    · rintro ⟨hy, hz⟩
      have hn := countLogCone_penalties_nonneg H r hI hy
      exact ⟨hy, by linarith [hn.1, hn.2.1, hn.2.2],
        by linarith [hn.1, hn.2.1, hn.2.2], by linarith [hn.1, hn.2.1, hn.2.2]⟩

def nonemptyRelativeEntropyProperCone : ProperCone ℝ (NonemptySubset I → ℝ) :=
  (almostEntropicCone I).comap (entropyRelativeContinuous.comp extendNonemptyContinuous)

theorem mem_nonemptyRelativeEntropyProperCone (hMC : TightPartPreservesAlmostEntropic I)
    (x : NonemptySubset I → ℝ) :
    x ∈ nonemptyRelativeEntropyProperCone ↔ extendNonemptyLinear x ∈ relativeEntropyCone := by
  change entropyRelativeMap (extendNonemptyLinear x) ∈ almostEntropicCone I ↔ _
  exact (mem_relativeEntropyCone_iff hMC _).symm

theorem densityFlatFace_upper (hMC : TightPartPreservesAlmostEntropic I)
    (H : SimpleGraph V) (r : (I × Fin k) ↪ V) (hI : 0 < Fintype.card I)
    {y : ProfileIndex I → ℝ} (hy : y ∈ densityFlatFace H r) :
    extendNonemptyLinear (profileQ y) ∈ relativeEntropyCone ∧
      flatProfile (profileBase y, profileQ y) = y := by
  refine ⟨?_, (densityProfile_flat_iff y).mp hy.2⟩
  apply (mem_nonemptyRelativeEntropyProperCone hMC _).mp
  apply closedConicHull_zeroError (densityLogGenerators (profileGraph H r))
    nonemptyRelativeEntropyProperCone profileQ.toContinuousLinearMap
    densityProfileU.toContinuousLinearMap densityProfileV.toContinuousLinearMap ?_ hy.1 hy.2.1 hy.2.2
  rintro _ ⟨W, _, _, G, hG, rfl⟩
  obtain ⟨d, hd, hb⟩ := densityProfile_common_bounds hMC H r G
    ((profileGraph_positive_iff H r G).mp hG) hI
  refine ⟨restrictNonemptyLinear d, ?_, hb⟩
  rw [mem_nonemptyRelativeEntropyProperCone hMC,
    extend_restrict_normalized d (relativeEntropyCone_normalized hd)]
  exact hd

theorem countEntropyFace_upper (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hI : 0 < Fintype.card I) {y : ProfileIndex I → ℝ} (hy : y ∈ countEntropyFace H r) :
    extendNonemptyLinear (profileQ y) ∈ almostEntropicCone I ∧
      profileBase y = extendNonemptyLinear (profileQ y) Finset.univ ∧
      flatProfile (profileBase y, profileQ y) = y := by
  refine ⟨?_, sub_eq_zero.mp hy.2.2.2,
    (countProfile_flat_iff y).mp ⟨hy.2.1, hy.2.2.1⟩⟩
  change profileQ y ∈ (almostEntropicCone I).comap extendNonemptyContinuous
  apply closedConicHull_zeroError (countLogGenerators (profileGraph H r))
    ((almostEntropicCone I).comap extendNonemptyContinuous) profileQ.toContinuousLinearMap
    countProfileV.toContinuousLinearMap countProfileU.toContinuousLinearMap ?_ hy.1 hy.2.2.1 hy.2.1
  rintro _ ⟨W, _, _, G, hG, rfl⟩
  obtain ⟨h, hh, hb⟩ := countProfile_common_bounds H r G
    ((profileGraph_positive_iff H r G).mp hG) hI
  refine ⟨restrictNonemptyLinear h, ?_, hb⟩
  change extendNonemptyLinear (restrictNonemptyLinear h) ∈ almostEntropicCone I
  rwa [extend_restrict_normalized h (almostEntropic_empty hh)]

end

#print axioms densityFlatFace_exposed
#print axioms countEntropyFace_exposed
#print axioms densityFlatFace_upper
#print axioms countEntropyFace_upper

end EntropyConesInGraphHomomorphismProfiles

