import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyIdentities
import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalTotalCorrelation

/-!
# Conditioning, coordinate pullbacks, and contraction of the entropy cone

Conditioning is a finite nonnegative sum of actual normalized fiber laws.
Null fibers contribute zero. Continuity then gives contraction of the closed
cone, with no external entropy-cone premise.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I J : Type} [Fintype Ω] [Fintype Ξ]
variable {α : I → Type} [∀ i, Fintype (α i)]

theorem conditionalEntropyVector_eq_sum (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (Y : Ω → Ξ) :
    conditionalEntropyVector w X Y =
      ∑ y, (finitePushforward w Y y) • entropyVector (conditionalWeight w Y y) X := by
  funext A
  simp only [conditionalEntropyVector, conditionalEntropy, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, entropyVector, marginalWeight]

/-- Conditional entropy vectors are almost entropic, even for unnormalized
nonnegative weights. The probability case is the usual conditional law. -/
theorem conditionalEntropyVector_mem_almostEntropic {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i) (Y : Ω → Ξ) :
    conditionalEntropyVector w X Y ∈ almostEntropicCone I := by
  rw [conditionalEntropyVector_eq_sum]
  apply (almostEntropicCone I).sum_mem
  intro y _
  by_cases hy : finitePushforward w Y y = 0
  · simpa only [hy, zero_smul] using zero_mem_almostEntropicCone I
  · exact almostEntropicCone_smul
      (entropicVectors_subset_almostEntropicCone I
        (entropyVector_mem_entropic _ (conditionalWeight_nonneg hw Y y)
          (conditionalWeight_sum Y y hy) X))
      (finitePushforward_nonneg hw Y y)

omit [Fintype Ω] [Fintype Ξ] in
/-- A continuous linear operation preserving exact entropy generators into
the almost-entropic cone also preserves their closed conic hull. -/
theorem almostEntropic_map_of_entropic
    (L : (Finset I → ℝ) →L[ℝ] (Finset J → ℝ))
    (hL : ∀ h ∈ EntropicVectors I, L h ∈ almostEntropicCone J)
    {h : Finset I → ℝ} (hh : h ∈ almostEntropicCone I) :
    L h ∈ almostEntropicCone J := by
  apply closure_minimal ?_ ((almostEntropicCone_isClosed J).preimage L.continuous) hh
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hL x hx
  | zero =>
    change L 0 ∈ almostEntropicCone J
    simpa only [map_zero] using zero_mem_almostEntropicCone J
  | add x y _ _ hx hy =>
    change L (x + y) ∈ almostEntropicCone J
    simpa only [map_add] using almostEntropicCone_add hx hy
  | smul a x _ hx =>
    change L ((a : ℝ) • x) ∈ almostEntropicCone J
    simpa only [map_smul] using almostEntropicCone_smul hx a.property

omit [Fintype Ω] [Fintype Ξ] in
def entropyCoordinatePullback (f : I → J) :
    (Finset J → ℝ) →L[ℝ] (Finset I → ℝ) where
  toFun h A := h (A.image f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun A => continuous_apply (A.image f)

omit [Fintype Ω] [Fintype Ξ] in
/-- Duplication and forgetting of coordinates preserve exact finite entropy
vectors, with no injectivity requirement on the coordinate map. -/
theorem entropic_pullback {h : Finset J → ℝ} (hh : h ∈ EntropicVectors J)
    (f : I → J) : (fun A => h (A.image f)) ∈ EntropicVectors I := by
  obtain ⟨Ω, hΩ, β, hβ, w, X, hw, hwsum, rfl⟩ := hh
  letI := hΩ
  letI := hβ
  have he : (fun A => entropyVector w X (A.image f)) =
      entropyVector w (fun x i => X x (f i)) := by
    funext A
    exact (entropyVector_pullback w X f A).symm
  rw [he]
  exact entropyVector_mem_entropic w hw hwsum _

omit [Fintype Ω] [Fintype Ξ] in
theorem almostEntropic_pullback {h : Finset J → ℝ} (hh : h ∈ almostEntropicCone J)
    (f : I → J) : (fun A => h (A.image f)) ∈ almostEntropicCone I :=
  almostEntropic_map_of_entropic (entropyCoordinatePullback f)
    (fun _ hg => entropicVectors_subset_almostEntropicCone I (entropic_pullback hg f)) hh

omit [Fintype Ω] [Fintype Ξ] in
/-- Coordinate pullback followed by conditioning on a fixed coordinate set. -/
def entropyContractionMap (f : I → J) (C : Finset J) :
    (Finset J → ℝ) →L[ℝ] (Finset I → ℝ) where
  toFun h A := h (A.image f ∪ C) - h C
  map_add' h g := by
    funext A
    simp only [Pi.add_apply]
    ring
  map_smul' c h := by
    funext A
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := continuous_pi fun A =>
    (continuous_apply (A.image f ∪ C)).sub (continuous_apply C)

variable {β : J → Type} [∀ j, Fintype (β j)]

theorem entropyContractionMap_entropyVector {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ j, β j) (f : I → J) (C : Finset J) :
    entropyContractionMap f C (entropyVector w X) =
      conditionalEntropyVector w (fun x i => X x (f i)) (restrictObservation X C) := by
  funext A
  change _ = conditionalEntropy w _ (restrictObservation X C)
  rw [conditionalEntropy_eq_of_same_fibers hw _ (restrictObservation X (A.image f))
    (restrictObservation X C) (restrictObservation_pullback_same_fibers X f A),
    conditionalEntropy_restrictObservation hw]
  rfl

omit [Fintype Ω] [Fintype Ξ] in
/-- Contraction along arbitrary fixed coordinates preserves the almost-
entropic cone. The retained coordinate map may repeat coordinates or meet C. -/
theorem almostEntropic_contraction {h : Finset J → ℝ}
    (hh : h ∈ almostEntropicCone J) (f : I → J) (C : Finset J) :
    (fun A => h (A.image f ∪ C) - h C) ∈ almostEntropicCone I := by
  apply almostEntropic_map_of_entropic (entropyContractionMap f C) ?_ hh
  intro g hg
  obtain ⟨Ω, hΩ, β, hβ, w, X, hw, _hwsum, rfl⟩ := hg
  letI := hΩ
  letI := hβ
  rw [entropyContractionMap_entropyVector hw X f C]
  exact conditionalEntropyVector_mem_almostEntropic hw _ _

omit [Fintype Ω] [Fintype Ξ] in
theorem almostEntropic_sum_contraction [Fintype J]
    {h : Finset (I ⊕ J) → ℝ} (hh : h ∈ almostEntropicCone (I ⊕ J)) :
    (fun A : Finset I =>
      h (A.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr) -
        h (Finset.univ.map Function.Embedding.inr)) ∈ almostEntropicCone I := by
  have hc := almostEntropic_contraction hh (Function.Embedding.inl : I ↪ I ⊕ J)
    (Finset.univ.map Function.Embedding.inr)
  convert hc using 1
  funext A
  apply congrArg (fun s => h s - h (Finset.univ.map Function.Embedding.inr))
  ext x
  simp

#print axioms conditionalEntropyVector_mem_almostEntropic
#print axioms almostEntropic_contraction
#print axioms almostEntropic_pullback

end
end EntropyConesInGraphHomomorphismProfiles
