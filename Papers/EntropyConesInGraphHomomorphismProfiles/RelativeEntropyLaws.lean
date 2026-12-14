import Papers.EntropyConesInGraphHomomorphismProfiles.MarginalRelativeEntropy
import Papers.EntropyConesInGraphHomomorphismProfiles.RelativeEntropyCone

/-! # Actual finite relative-entropy vectors belong to the manuscript's cone -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω I : Type} [Fintype Ω] {α : I → Type} [∀ i, Fintype (α i)]

/-- The membership statement uses actual marginal laws. It needs no external
entropy-cone preservation input. References may vanish on null letters. -/
theorem relativeEntropyVector_mem_relativeEntropyCone {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 ≤ r i y) (hrsum : ∀ i, ∑ y, r i y = 1)
    (hsupport : ∀ i y, r i y = 0 → finitePushforward w (fun x => X x i) y = 0) :
    relativeEntropyVector w X r ∈ relativeEntropyCone := by
  refine ⟨fun i => finiteKL (finitePushforward w (fun x => X x i)) (r i), ?_,
    entropyVector w X,
    entropicVectors_subset_almostEntropicCone I (entropyVector_mem_entropic w hw hwsum X),
    relativeEntropyVector_decomposition hw X r hsupport⟩
  intro i
  exact finiteKL_nonneg (finitePushforward_nonneg hw _) (hr i)
    (by simpa only [sum_finitePushforward] using hwsum) (hrsum i) (hsupport i)

/-- Full-support product references are the special case used by the moment
construction of `lem:common`. The actual law may still have zero weights. -/
theorem relativeEntropyVector_mem_of_pos {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (r : ∀ i, α i → ℝ)
    (hr : ∀ i y, 0 < r i y) (hrsum : ∀ i, ∑ y, r i y = 1) :
    relativeEntropyVector w X r ∈ relativeEntropyCone :=
  relativeEntropyVector_mem_relativeEntropyCone hw hwsum X r
    (fun i y => (hr i y).le) hrsum (fun i y hzero => ((hr i y).ne' hzero).elim)

/-- Every vector in the manuscript's relative-entropy cone is nonnegative.
This uses proved entropy subadditivity, without the external tight-part input. -/
theorem relativeEntropyCone_nonneg {x : Finset I → ℝ}
    (hx : x ∈ relativeEntropyCone) (A : Finset I) : 0 ≤ x A := by
  obtain ⟨b, hb, h, hh, rfl⟩ := hx
  exact add_nonneg (Finset.sum_nonneg fun i _ => hb i)
    (almostEntropic_totalCorrelation_nonneg hh A)

theorem relativeEntropyCone_smul {x : Finset I → ℝ} {c : ℝ}
    (hx : x ∈ relativeEntropyCone) (hc : 0 ≤ c) : c • x ∈ relativeEntropyCone := by
  obtain ⟨b, hb, h, hh, rfl⟩ := hx
  refine ⟨c • b, fun i => mul_nonneg hc (hb i), c • h,
    almostEntropicCone_smul hh hc, ?_⟩
  rw [map_smul, map_smul, smul_add]

#print axioms relativeEntropyVector_mem_relativeEntropyCone
#print axioms relativeEntropyCone_nonneg

end

end EntropyConesInGraphHomomorphismProfiles
