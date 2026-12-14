import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.PairInequality

/-! # Theorem 1.3 and Corollary 1.4 in the 14 December sign convention

The same executable graph codes are used in both results. Their common
edge count is positive, so the normalized comparisons in VerifiedMain
give the ordinary density comparisons even at zero.
-/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

/-- The two Boolean graph outputs on the original rational input. -/
abbrev plus (p k : ℕ) (c : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  informationFCode p k (-c)

abbrev minus (p k : ℕ) (c : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  informationGCode p k (-c)

/-- The exact rational transpose of `-c` feeds the common compiler. -/
theorem pair_codes (p k : ℕ) (c : NonemptySubset (Fin p) → ℚ) :
    (plus p k c, minus p k c) = comparisonGraphCodes (ProfileTemplates.transferGraph p k)
      (Set.range (ProfileTemplates.transferAnchors p k)) (ProfileTemplates.transferRoots p k)
      (gamma c) := rfl

/-- Theorem 1.3 (`thm:pair`). The structural guarantee on these codes fixes
the core `transferGraph p k` and the component bound `informationComponentBound p k`
independently of c, and includes exact connectivity k and equal positive edge counts. -/
theorem one_comparison (p k : ℕ) (hp : 0 < p) (hk : 0 < k)
    (c : NonemptySubset (Fin p) → ℚ) :
    InformationOutputGuarantees p k (-c) ∧
      (Valid c ↔ ∀ W : Graphon, W.homDensity (plus p k c).graph ≥
        W.homDensity (minus p k c).graph) ∧
      (Valid c ↔ ∀ (T : Type) [Fintype T] (G : SimpleGraph T),
        homDensity (plus p k c).graph G ≥ homDensity (minus p k c).graph G) := by
  obtain ⟨h, hf, hw⟩ :=
    information_inequalities_as_graph_comparisons_verified p k hp hk (-c)
  have he := lt_of_lt_of_eq h.positiveEdges h.equalEdges
  refine ⟨h, (valid_iff c).trans (hw.trans ?_), (valid_iff c).trans (hf.trans ?_)⟩
  · exact forall_congr' fun W => normalizedGraphonDensity_le_iff _ _ W he h.equalEdges.symm
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun G =>
    normalizedHomDensity_le_iff _ _ G he h.equalEdges.symm

set_option maxHeartbeats 800000 in
/-- Corollary 1.4 (`cor:finite`). The actual tensor host allows any nonempty
finite family, including empty factors. The numerical product statement also
includes the empty family, whose two products equal one. -/
theorem no_fixed_test_size (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ c : NonemptySubset (Fin 4) → ℚ,
      InformationOutputGuarantees 4 k (-c) ∧
      (∀ (T : Type) [Fintype T] (G : SimpleGraph T), Fintype.card T ≤ N →
        homDensity (plus 4 k c).graph G ≥ homDensity (minus 4 k c).graph G) ∧
      (∀ (S : Type) [Fintype S] [Nonempty S] (T : S → Type) [∀ s, Fintype (T s)]
        (G : ∀ s, SimpleGraph (T s)), (∀ s, Fintype.card (T s) ≤ N) →
        homDensity (plus 4 k c).graph (tensorFamily G) ≥
          homDensity (minus 4 k c).graph (tensorFamily G)) ∧
      (∀ (S : Type) [Fintype S] (T : S → Type) [∀ s, Fintype (T s)]
        (G : ∀ s, SimpleGraph (T s)), (∀ s, Fintype.card (T s) ≤ N) →
        (∏ s, homDensity (plus 4 k c).graph (G s)) ≥
          ∏ s, homDensity (minus 4 k c).graph (G s)) ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
        homDensity (plus 4 k c).graph G < homDensity (minus 4 k c).graph G := by
  obtain ⟨a,h,hsmall,htensor,_,n,H,hH⟩ := no_bounded_order_test_verified k hk N
  obtain ⟨c,rfl⟩ : ∃ c : NonemptySubset (Fin 4) → ℚ, -c = a := ⟨-a,neg_neg a⟩
  have he := lt_of_lt_of_eq h.positiveEdges h.equalEdges
  have hb (T : Type) [Fintype T] (G : SimpleGraph T) (hT : Fintype.card T ≤ N) :=
    (normalizedHomDensity_le_iff _ _ G he h.equalEdges.symm).mp (hsmall T G hT)
  refine ⟨c,h,hb,?_,?_,n,H,(normalizedHomDensity_lt_iff _ _ H h.positiveEdges h.equalEdges).mp hH⟩
  · intro S _ _ T _ G hT
    exact (normalizedHomDensity_le_iff _ _ _ he h.equalEdges.symm).mp (htensor S T G hT)
  intro S _ T _ G hT
  exact Finset.prod_le_prod (fun s _ => homDensity_nonneg _ (G s))
    (fun s _ => hb _ (G s) (hT s))

#print axioms plus
#print axioms minus
#print axioms pair_codes
#print axioms one_comparison
#print axioms no_fixed_test_size

end EntropyConesInGraphHomomorphismProfiles.Geometry
