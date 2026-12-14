import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEBasic

/-! # Induction for finite sign families

Removing one polynomial of largest positive degree permits us to adjoin
all derivatives and then any finite family of strictly lower degree.
The second induction counts only polynomials of the current top degree.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section
open Polynomial

variable {I : Type}

/-- Close a finite family under derivatives without raising its degree bound. -/
private theorem close_derivatives (d : ℕ) (P : Finset (Param I))
    (hP : ∀ q ∈ P, q.natDegree ≤ d) :
    ∃ T : Finset (Param I), P ⊆ T ∧ ClosedUnderD T ∧ ∀ q ∈ T, q.natDegree ≤ d := by
  induction d generalizing P with
  | zero =>
    refine ⟨insert 0 P, Finset.subset_insert _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      rw [derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (hP q hq))]
      exact Finset.mem_insert_self _ _
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      exact hP q hq
  | succ d ih =>
    obtain ⟨T, hT, hD, ht⟩ := ih (P.image derivative) (by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact (natDegree_derivative_le q).trans (Nat.sub_le_sub_right (hP q hq) 1))
    refine ⟨P ∪ T, Finset.subset_union_left, ?_, ?_⟩
    · intro q hq
      apply Finset.mem_union_right
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hT (Finset.mem_image_of_mem _ hq)
      exact hD q hq
    · intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hP q hq
      exact Nat.le_succ_of_le (ht q hq)

/-- Induction on the degree bound and the number of polynomials attaining
it. The new lower-degree family may depend on the derivative-closed family. -/
theorem degree_induction (H : Finset (Param I) → Prop)
    (base : ∀ P, (∀ p ∈ P, p.natDegree = 0) → H P)
    (step : ∀ (P : Finset (Param I)) (p : Param I), p ∈ P → 0 < p.natDegree →
      ∀ Q : Finset (Param I), ClosedUnderD Q → derivative p ∈ Q →
        (∀ q ∈ P, q ≠ p → q ∈ Q) → (∀ q ∈ Q, q.natDegree ≤ p.natDegree) →
        (∀ R : Finset (Param I), (∀ r ∈ R, r.natDegree < p.natDegree) → H (Q ∪ R)) → H P)
    (P : Finset (Param I)) : H P := by
  suffices main : ∀ (d : ℕ) (S : Finset (Param I)), (∀ q ∈ S, q.natDegree ≤ d) → H S from
    main (P.sup natDegree) P (fun _ hq => Finset.le_sup (f := natDegree) hq)
  intro d
  induction d with
  | zero =>
    intro S hS
    exact base S fun q hq => Nat.eq_zero_of_le_zero (hS q hq)
  | succ d ih =>
    intro S hS
    let top := fun q : Param I => q.natDegree = d + 1
    generalize hcard : (S.filter top).card = m
    induction m using Nat.strong_induction_on generalizing S with
    | h m lower =>
      by_cases hs : (S.filter top).Nonempty
      · obtain ⟨p, hp⟩ := hs
        obtain ⟨hpS, hpdeg⟩ := Finset.mem_filter.mp hp
        change p.natDegree = d + 1 at hpdeg
        obtain ⟨T, hT, hD, ht⟩ := close_derivatives d (S.image derivative) (by
          intro r hr
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
          exact (natDegree_derivative_le q).trans (Nat.sub_le_sub_right (hS q hq) 1))
        let Q := S.erase p ∪ T
        have hQ : ∀ q ∈ Q, q.natDegree ≤ p.natDegree := by
          intro q hq
          rw [hpdeg]
          rcases Finset.mem_union.mp hq with hq | hq
          · exact hS q (Finset.mem_of_mem_erase hq)
          exact Nat.le_succ_of_le (ht q hq)
        refine step S p hpS (by omega) Q ?_ ?_ ?_ hQ ?_
        · intro q hq
          apply Finset.mem_union_right
          rcases Finset.mem_union.mp hq with hq | hq
          · exact hT (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hq))
          exact hD q hq
        · exact Finset.mem_union_right _ (hT (Finset.mem_image_of_mem _ hpS))
        · exact fun q hq hne => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hq⟩)
        intro R hR
        have hsub : (Q ∪ R).filter top ⊆ (S.filter top).erase p := by
          intro q hq
          obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
          change q.natDegree = d + 1 at heq
          rcases Finset.mem_union.mp hmem with hqQ | hqR
          · rcases Finset.mem_union.mp hqQ with hqS | hqT
            · obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hqS
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hq', heq⟩⟩
            have := ht q hqT
            omega
          have := hR q hqR
          omega
        have hlt : ((Q ∪ R).filter top).card < m := by
          rw [← hcard]
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hp)
        refine lower _ hlt (Q ∪ R) ?_ rfl
        intro q hq
        rw [← hpdeg]
        rcases Finset.mem_union.mp hq with hq | hq
        · exact hQ q hq
        exact (hR q hq).le
      apply ih S
      intro q hq
      have hne : q.natDegree ≠ d + 1 := fun heq =>
        hs ⟨q, Finset.mem_filter.mpr ⟨hq, heq⟩⟩
      have := hS q hq
      omega

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
