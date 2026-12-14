import Papers.EntropyConesInGraphHomomorphismProfiles.ComparisonNormalization
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonPairComparison
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteHostTests

/-! # Universal and bounded-host comparisons in the manuscript's normalization -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {V U : Type} [Fintype V] [Fintype U]

theorem normalizedComparison_iff_finite [Nonempty V] [Nonempty U]
    (F : SimpleGraph V) (G : SimpleGraph U)
    (he : 0 < F.edgeSet.ncard) (hef : F.edgeSet.ncard = G.edgeSet.ncard) :
    (∀ W : Graphon, normalizedGraphonDensity F W ≤ normalizedGraphonDensity G W) ↔
      ∀ (T : Type) [Fintype T] (H : SimpleGraph T),
        normalizedHomDensity F H ≤ normalizedHomDensity G H := by
  simp_rw [normalizedGraphonDensity_le_iff F G _ he hef,
    normalizedHomDensity_le_iff F G _ he hef]
  exact Graphon.homDensity_le_iff_finite F G

theorem finiteHostTests_normalized_comparison [Nonempty V] [Nonempty U]
    {N : ℕ} (F : SimpleGraph V) (G : SimpleGraph U)
    (he : 0 < F.edgeSet.ncard) (hef : F.edgeSet.ncard = G.edgeSet.ncard)
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity G (finiteHostTestGraph i))
    {T : Type} [Fintype T] (H : SimpleGraph T) (hN : Fintype.card T ≤ N) :
    normalizedHomDensity F H ≤ normalizedHomDensity G H := by
  rw [normalizedHomDensity_le_iff F G H he hef]
  cases isEmpty_or_nonempty T with
  | inl hT =>
    letI := hT
    simp only [homDensity_empty_host, le_refl]
  | inr hT =>
    letI := hT
    exact finiteHostTests_comparison F G htests H hN

theorem finiteHostTests_normalized_tensor_comparison {N : ℕ}
    (F : SimpleGraph V) (G : SimpleGraph U)
    (he : 0 < F.edgeSet.ncard) (hef : F.edgeSet.ncard = G.edgeSet.ncard)
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity G (finiteHostTestGraph i))
    {S : Type} [Fintype S] [Nonempty S] {T : S → Type}
    [∀ s, Fintype (T s)] [∀ s, Nonempty (T s)]
    (H : ∀ s, SimpleGraph (T s)) (hN : ∀ s, Fintype.card (T s) ≤ N) :
    normalizedHomDensity F (tensorFamily H) ≤ normalizedHomDensity G (tensorFamily H) := by
  rw [normalizedHomDensity_le_iff F G _ he hef]
  exact finiteHostTests_tensor_comparison F G htests H hN

/-- This also includes the empty product, whose two sides are both 1.
For nonempty index types these products are the genuine tensor-host densities. -/
theorem finiteHostTests_densityProduct_comparison [Nonempty V] [Nonempty U]
    {N : ℕ} (F : SimpleGraph V) (G : SimpleGraph U)
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity G (finiteHostTestGraph i))
    {S : Type} [Fintype S] {T : S → Type} [∀ s, Fintype (T s)]
    (H : ∀ s, SimpleGraph (T s)) (hN : ∀ s, Fintype.card (T s) ≤ N) :
    (∏ s, homDensity F (H s)) ≤ ∏ s, homDensity G (H s) := by
  apply Finset.prod_le_prod (fun s _ => homDensity_nonneg F (H s))
  intro s _
  cases isEmpty_or_nonempty (T s) with
  | inl hT =>
    letI := hT
    simp only [homDensity_empty_host, le_refl]
  | inr hT =>
    letI := hT
    exact finiteHostTests_comparison F G htests (H s) (hN s)


/-- Empty factors are allowed as well: then the actual tensor host is empty
and both nonempty source graphs have density zero. -/
theorem finiteHostTests_normalized_tensor_comparison_all [Nonempty V] [Nonempty U]
    {N : ℕ} (F : SimpleGraph V) (G : SimpleGraph U)
    (he : 0 < F.edgeSet.ncard) (hef : F.edgeSet.ncard = G.edgeSet.ncard)
    (htests : ∀ i : FiniteHostTestIndex N,
      homDensity F (finiteHostTestGraph i) ≤ homDensity G (finiteHostTestGraph i))
    {S : Type} [Fintype S] [Nonempty S] {T : S → Type} [∀ s, Fintype (T s)]
    (H : ∀ s, SimpleGraph (T s)) (hN : ∀ s, Fintype.card (T s) ≤ N) :
    normalizedHomDensity F (tensorFamily H) ≤ normalizedHomDensity G (tensorFamily H) := by
  cases isEmpty_or_nonempty (∀ s, T s) with
  | inl hT =>
    letI := hT
    rw [normalizedHomDensity_le_iff F G _ he hef]
    simp only [homDensity_empty_host, le_refl]
  | inr hT =>
    letI : ∀ s, Nonempty (T s) := fun s => ⟨Classical.choice hT s⟩
    exact finiteHostTests_normalized_tensor_comparison F G he hef htests H hN

end

#print axioms normalizedComparison_iff_finite
#print axioms finiteHostTests_normalized_tensor_comparison

end EntropyConesInGraphHomomorphismProfiles



