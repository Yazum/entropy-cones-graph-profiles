import Papers.EntropyConesInGraphHomomorphismProfiles.QuasiUniformTables

/-! # Quasi-uniform realization with no unused alphabet letters

This strengthens the count-host interface by retaining a property already
true of the empirical type-class construction. No alphabet-size assumption
is made on almost-entropic vectors.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type}

def QuasiUniformTable.UsesAllLetters (T : QuasiUniformTable I) : Prop :=
  ∀ i (a : T.alphabet i), ∃ r ∈ T.rows, r i = a

theorem entropic_exists_used_table_sequence {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      (∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
        atTop (𝓝 (h A))) ∧ (∀ n, (T n).UsesAllLetters) := by
  obtain ⟨Ω, instΩ, α, instα, p, X, hp, hsum, rfl⟩ := hh
  letI := instΩ
  letI := instα
  haveI : Nonempty Ω := by
    by_contra hn
    haveI : IsEmpty Ω := not_nonempty_iff.mp hn
    simp at hsum
  refine ⟨empiricalTable p X, fun n => (Fintype.card (ApproximationPositions p n) : ℝ),
    ?_, approximationSize_tendsto hp hsum, empiricalTable_projection_tendsto hp hsum X, ?_⟩
  · intro n
    exact Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (ApproximationPositions p n))
  · intro n i a
    exact typeClassTable_uses_all_letters (X ∘ approximationWord p n) i a

/-- The count realization uses exactly the occurring letters, even when some
limiting entropy coordinates are zero. -/
theorem almostEntropic_exists_used_table_sequence [Fintype I] {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      (∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
        atTop (𝓝 (h A))) ∧ (∀ n, (T n).UsesAllLetters) := by
  have hh' : h ∈ closure (EntropicVectors I) := by
    simpa only [← almostEntropicCone_eq_closure] using hh
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.mp hh'
  choose T L hpos htop hproj hused using fun n => entropic_exists_used_table_sequence (hu n)
  have hex (n : ℕ) : ∃ k,
      (n : ℝ) + 1 ≤ L n k ∧
      (∀ A, |Real.log ((T n k).projectionSupport A).card / L n k - u n A| <
        1 / ((n : ℝ) + 1)) := by
    have heps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hS := (htop n).eventually (eventually_ge_atTop ((n : ℝ) + 1))
    have hP : ∀ᶠ k in atTop, ∀ A,
        |Real.log ((T n k).projectionSupport A).card / L n k - u n A| <
          1 / ((n : ℝ) + 1) := by
      apply eventually_all.mpr
      intro A
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hproj n A) _ heps)
    exact (hS.and hP).exists
  choose k hkS hkP using hex
  refine ⟨fun n => T n (k n), fun n => L n (k n), fun n => hpos n (k n),
    tendsto_atTop_mono hkS (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
    ?_, fun n => hused n (k n)⟩
  intro A
  have he : Tendsto (fun n => Real.log ((T n (k n)).projectionSupport A).card /
      L n (k n) - u n A) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hkP n A).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hhA := (continuous_apply A).continuousAt.tendsto.comp hul
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add hhA

#print axioms almostEntropic_exists_used_table_sequence

end
end EntropyConesInGraphHomomorphismProfiles
