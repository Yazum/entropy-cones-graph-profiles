import Papers.EntropyConesInGraphHomomorphismProfiles.VerifiedMain

/-! # The entropy cone in the two references

The reference uses bits and only nonempty coordinates. The source of our
two charts is exactly its closed conic hull, with no alphabet bound.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section

abbrev Subsets (p : ℕ) := NonemptySubset (Fin p)
abbrev Slots (p : ℕ) := ProfileIndex (Fin p)

def bitVectors (p : ℕ) : Set (Subsets p → ℝ) :=
  (fun h => (Real.log 2)⁻¹ • restrictNonemptyContinuous h) '' EntropicVectors (Fin p)

def entropyCone (p : ℕ) : ProperCone ℝ (Subsets p → ℝ) :=
  closedConicHull (bitVectors p)

theorem entropyCone_eq (p : ℕ) :
    (entropyCone p : Set (Subsets p → ℝ)) = nonemptyAlmostEntropicCone := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  apply Set.Subset.antisymm
  · change entropyCone p ≤ (almostEntropicCone (Fin p)).comap extendNonemptyContinuous
    apply (closedConicHull_le_iff _ _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ((almostEntropicCone (Fin p)).comap extendNonemptyContinuous).smul_mem
      ((mem_almostEntropic_iff_nonempty x).mp
        (entropicVectors_subset_almostEntropicCone _ hx)).2 (inv_nonneg.mpr hl.le)
  · have h : almostEntropicCone (Fin p) ≤ (entropyCone p).comap restrictNonemptyContinuous := by
      apply (closedConicHull_le_iff _ _).mpr
      intro x hx
      have hmem : (Real.log 2)⁻¹ • restrictNonemptyContinuous x ∈ entropyCone p :=
        subset_closedConicHull (bitVectors p) ⟨x,hx,rfl⟩
      have h' := (entropyCone p).smul_mem hmem hl.le
      rw [smul_inv_smul₀ hl.ne'] at h'
      exact h'
    intro y hy
    have hm : restrictNonemptyContinuous (extendNonemptyContinuous y) ∈ entropyCone p := h hy
    change restrictNonemptyLinear (extendNonemptyLinear y) ∈ entropyCone p at hm
    rwa [restrict_extendNonempty] at hm

theorem bits_valid_iff {p : ℕ} (a : Subsets p → ℚ) :
    (∀ h ∈ entropyCone p, ∑ A, (a A : ℝ) * h A ≤ 0) ↔ InformationInequalityValid a := by
  rw [informationInequalityValid_iff_almostEntropic]
  constructor
  · intro h x hx
    have he : restrictNonemptyContinuous x ∈ (entropyCone p : Set (Subsets p → ℝ)) := by
      rw [entropyCone_eq]
      exact ((mem_almostEntropic_iff_nonempty x).mp hx).2
    exact h _ he
  intro h x hx
  change x ∈ (entropyCone p : Set (Subsets p → ℝ)) at hx
  rw [entropyCone_eq] at hx
  have h' := h (extendNonemptyContinuous x) hx
  change ∑ A, (a A : ℝ) * restrictNonemptyLinear (extendNonemptyLinear x) A ≤ 0 at h'
  rwa [restrict_extendNonempty] at h'

end
end EntropyConesInGraphHomomorphismProfiles.Applications
