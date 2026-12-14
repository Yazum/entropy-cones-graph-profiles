import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalTightLimit
import Papers.EntropyConesInGraphHomomorphismProfiles.RelativeEntropyCone

/-!
# Tight/modular preservation without an external premise

This proves the existing `TightModularInput`. The proof uses the necessary
one-coordinate case of principal contraction: a genuine random hash is added,
then conditioned on. Applying that operation successively to all coordinates
removes precisely the modular last increments. This is an alternative proof
of Matúš--Csirmaz, arXiv:1310.5957v1, Theorem 1, rather than a claim to have
formalized every assertion of the more general 2007 convolution theorem.
-/

open scoped BigOperators Classical Topology

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} [Fintype I]

omit [Fintype I] in
/-- Conditional subadditivity passes from finite entropy vectors to their
actual closure, for all overlapping or empty coordinate sets. -/
theorem almostEntropic_conditional_subadditivity {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (A B C : Finset I) :
    0 ≤ h (A ∪ C) + h (B ∪ C) - h C - h (A ∪ B ∪ C) := by
  have hc : IsClosed {g : Finset I → ℝ |
      0 ≤ g (A ∪ C) + g (B ∪ C) - g C - g (A ∪ B ∪ C)} :=
    isClosed_le continuous_const
      ((((continuous_apply (A ∪ C)).add (continuous_apply (B ∪ C))).sub
        (continuous_apply C)).sub (continuous_apply (A ∪ B ∪ C)))
  apply closure_minimal ?_ hc
    (show h ∈ closure (EntropicVectors I) from by
      simpa only [← almostEntropicCone_eq_closure] using hh)
  intro g hg
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, _, rfl⟩ := hg
  letI := hΩ
  letI := hα
  exact entropyVector_conditional_subadditivity hw X A B C

/-- The final conditional increment is the smallest increment of a coordinate. -/
theorem almostEntropic_lastIncrement_le_insert_sub {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (i : I) (A : Finset I) (hi : i ∉ A) :
    lastIncrementMap h i ≤ h (insert i A) - h A := by
  have hAu : A ⊆ Finset.univ.erase i := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    exact hi (heq ▸ hj)
  have hu : Finset.univ.erase i ∪ A = Finset.univ.erase i :=
    Finset.union_eq_left.mpr hAu
  have hfull : ({i} : Finset I) ∪ Finset.univ.erase i ∪ A = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i)]
    exact Finset.union_eq_left.mpr (Finset.subset_univ A)
  have hs := almostEntropic_conditional_subadditivity hh {i} (Finset.univ.erase i) A
  rw [Finset.singleton_union, hu, hfull] at hs
  simpa only [lastIncrementMap_apply] using (by linarith :
    h Finset.univ - h (Finset.univ.erase i) ≤ h (insert i A) - h A)

/-- Remove only the last increment at one coordinate, retaining every other
entropy coordinate and all possible zero increments. -/
theorem almostEntropic_subtract_lastIncrement {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (i : I) :
    (h - modularMap (Pi.single i (lastIncrementMap h i))) ∈ almostEntropicCone I := by
  let δ := lastIncrementMap h i
  have hδ : 0 ≤ δ := almostEntropic_lastIncrement_nonneg hh i
  have hδi : δ ≤ h {i} := by
    have hx := almostEntropic_lastIncrement_le_insert_sub hh i ∅ (Finset.notMem_empty i)
    simpa only [Finset.insert_empty, almostEntropic_empty hh, sub_zero] using hx
  have hm := almostEntropic_principal_reduction hh i hδ hδi
  have he : (fun A => min (h (insert i A)) (h A + δ) - δ) =
      h - modularMap (Pi.single i δ) := by
    funext A
    simp only [Pi.sub_apply, modularMap_apply, Pi.single_apply]
    by_cases hi : i ∈ A
    · rw [Finset.insert_eq_of_mem hi, min_eq_left (by linarith)]
      simp [hi, Finset.sum_ite_eq']
    · have hx := almostEntropic_lastIncrement_le_insert_sub hh i A hi
      rw [min_eq_right (by dsimp only [δ]; linarith)]
      simp [hi, Finset.sum_ite_eq']
  rwa [he] at hm

/-- Remove the original last increments on any finite set of coordinates. -/
theorem almostEntropic_partial_tightening {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (S : Finset I) :
    (h - modularMap (fun i => if i ∈ S then lastIncrementMap h i else 0)) ∈
      almostEntropicCone I := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false]
    change (h - modularMap (0 : I → ℝ)) ∈ almostEntropicCone I
    simpa only [map_zero, sub_zero] using hh
  | @insert i S hi hS =>
    let b : I → ℝ := fun j => if j ∈ S then lastIncrementMap h j else 0
    let g := h - modularMap b
    have hg : g ∈ almostEntropicCone I := hS
    have hgi : lastIncrementMap g i = lastIncrementMap h i := by
      simp only [g, map_sub, lastIncrement_modular, Pi.sub_apply]
      simp only [b, hi, if_false, sub_zero]
    have hremove := almostEntropic_subtract_lastIncrement hg i
    rw [hgi] at hremove
    have hb : (fun j => if j ∈ insert i S then lastIncrementMap h j else 0) =
        b + Pi.single i (lastIncrementMap h i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [b, hi]
      · simp [b, hj]
    rw [hb, map_add]
    have he : h - (modularMap b + modularMap (Pi.single i (lastIncrementMap h i))) =
        g - modularMap (Pi.single i (lastIncrementMap h i)) := by
      dsimp only [g]
      abel
    rwa [he]

/-- Matúš--Csirmaz tight-part preservation, proved for arbitrary finite index
sets, including the empty index set. -/
theorem tightPart_preserves_almostEntropic {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) : tightPartMap h ∈ almostEntropicCone I := by
  have ht := almostEntropic_partial_tightening hh Finset.univ
  simpa only [Finset.mem_univ, if_true] using ht

/-- The direct-sum existence statement of Matúš--Csirmaz Corollary 2. -/
theorem mem_almostEntropic_iff_tight_modular (h : Finset I → ℝ) :
    h ∈ almostEntropicCone I ↔
      ∃ (t : Finset I → ℝ) (b : I → ℝ),
        t ∈ almostEntropicCone I ∧ lastIncrementMap t = 0 ∧
          (∀ i, 0 ≤ b i) ∧ h = t + modularMap b := by
  constructor
  · intro hh
    exact ⟨tightPartMap h, lastIncrementMap h, tightPart_preserves_almostEntropic hh,
      lastIncrement_tightPart h, almostEntropic_lastIncrement_nonneg hh,
      (tight_modular_decomposition h).symm⟩
  · rintro ⟨t, b, ht, _, hb, rfl⟩
    exact almostEntropicCone_add ht (modular_mem_almostEntropicCone b hb)

/-- The tight and modular summands are forced, so the decomposition is direct. -/
theorem tight_modular_summands_unique {h t : Finset I → ℝ} {b : I → ℝ}
    (ht : lastIncrementMap t = 0) (he : h = t + modularMap b) :
    t = tightPartMap h ∧ b = lastIncrementMap h := by
  have hb : lastIncrementMap h = b := by
    rw [he, map_add, lastIncrement_modular, ht, zero_add]
  refine ⟨?_, hb.symm⟩
  change t = h - modularMap (lastIncrementMap h)
  rw [hb, he]
  abel

/-- The former external input is now a theorem with no mathematical premises. -/
theorem tightModularInput : TightModularInput := by
  intro p _ h hh
  exact tightPart_preserves_almostEntropic hh

#print axioms almostEntropic_subtract_lastIncrement
#print axioms tightPart_preserves_almostEntropic
#print axioms tightModularInput
#print axioms mem_almostEntropic_iff_tight_modular

end
end EntropyConesInGraphHomomorphismProfiles
