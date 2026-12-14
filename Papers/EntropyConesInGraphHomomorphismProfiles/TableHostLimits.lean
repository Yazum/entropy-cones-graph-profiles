import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostLogCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.UsedQuasiUniformTables

/-!
# Entropy coordinates as limits of genuine ordinary table hosts

All hosts below are the constructors already counted. The positive common
scales diverge, and the common normalized moments are identically one.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

instance commonRowCopiesNonempty (T : QuasiUniformTable I) :
    Nonempty (Fin (commonTypeSize T / T.rows.card)) :=
  ⟨⟨0, Nat.div_pos (Nat.le_of_dvd (commonTypeSize_pos T) (rows_card_dvd_commonTypeSize T))
    (Finset.card_pos.mpr T.rows_nonempty)⟩⟩

instance commonAlphabetCopiesNonempty (T : QuasiUniformTable I) (i : I) :
    Nonempty (Fin (commonTypeSize T / Fintype.card (T.alphabet i))) :=
  ⟨⟨0, Nat.div_pos (Nat.le_of_dvd (commonTypeSize_pos T) (alphabet_card_dvd_commonTypeSize T i))
    (alphabet_card_pos T i)⟩⟩

instance commonTypeSizeNonempty (T : QuasiUniformTable I) : Nonempty (Fin (commonTypeSize T)) :=
  ⟨⟨0, commonTypeSize_pos T⟩⟩

/-- The chosen density realization, using one explicit common multiple. -/
abbrev canonicalDensityHost (T : QuasiUniformTable I) (H : SimpleGraph (Label I J)) :=
  densityGraph T (commonTypeSize T) H

theorem canonicalDensity_commonMoment (T : QuasiUniformTable I) {K : Type} [Fintype K]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : K → Finset I) (B : K → Finset J) (j : ℕ) :
    TemplateGluing.rootCommonMoment H (canonicalDensityHost T H)
      (fun i => selectedRootSet (A i) (B i)) j = 1 :=
  rootCommonMoment_eq_one T _ _ _ H hH hstar A B j

theorem count_commonMoment (T : QuasiUniformTable I) {K : Type} [Fintype K]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (A : K → Finset I) (B : K → Finset J) (j : ℕ) :
    TemplateGluing.rootCommonMoment H (countGraph T H)
      (fun i => selectedRootSet (A i) (B i)) j = 1 :=
  rootCommonMoment_eq_one T 1 (fun _ => 1) (fun _ => 1) H hH hstar A B j

theorem density_mass_tendsto {T : ℕ → QuasiUniformTable I} {L : ℕ → ℝ} {a : I → ℝ}
    (hL : Tendsto L atTop atTop)
    (ha : ∀ i, Tendsto (fun n => Real.log (Fintype.card ((T n).alphabet i)) / L n)
      atTop (𝓝 (a i)))
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    Tendsto (fun n => -Real.log (homDensity H (canonicalDensityHost (T n) H)) / L n)
      atTop (𝓝 (∑ i, a i)) := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ => ha i)
  have hc : Tendsto (fun n =>
      ((Fintype.card (Label I J) : ℝ) * Real.log (Fintype.card (Label I J) : ℝ)) / L n)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hh := hc.add hs
  simp only [zero_add] at hh
  convert hh using 1
  funext n
  rw [neg_log_densityGraph (T n) _ (commonTypeSize_pos _) (rows_card_dvd_commonTypeSize _)
    (alphabet_card_dvd_commonTypeSize _) H hH hstar, add_div, Finset.sum_div]

theorem density_q_tendsto {T : ℕ → QuasiUniformTable I} {L : ℕ → ℝ}
    {h : Finset I → ℝ} {a : I → ℝ}
    (hL : Tendsto L atTop atTop)
    (hp : ∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
      atTop (𝓝 (h A)))
    (ha : ∀ i, Tendsto (fun n => Real.log (Fintype.card ((T n).alphabet i)) / L n)
      atTop (𝓝 (a i)))
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) (A : Finset I) (B : Finset J) :
    Tendsto (fun n => Real.log (TemplateGluing.rootSecondMoment H
      (canonicalDensityHost (T n) H) (selectedRootSet A B)) / L n)
      atTop (𝓝 ((∑ i : A, a i.1) - h A)) := by
  have hs := tendsto_finsetSum Finset.univ (fun i : A => fun _ => ha i.1)
  have hc : Tendsto (fun n =>
      ((A.card + B.card : ℕ) * Real.log (Fintype.card (Label I J) : ℝ)) / L n)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hh := (hc.add hs).sub (hp A)
  simp only [zero_add] at hh
  convert hh using 1
  funext n
  rw [log_density_rootSecondMoment (T n) _ (commonTypeSize_pos _)
    (rows_card_dvd_commonTypeSize _) (alphabet_card_dvd_commonTypeSize _) H hH hstar,
    sub_div, add_div, Finset.sum_div]

/-- The count construction realizes every almost-entropic vector, using only
used letters, and realizes the mass coordinate h(N) at the same scale. -/
theorem almostEntropic_exists_count_host_limits {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, (T n).UsesAllLetters) ∧ (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      Tendsto (fun n => Real.log (homCount H (countGraph (T n) H)) / L n)
        atTop (𝓝 (h Finset.univ)) ∧
      (∀ A B, Tendsto (fun n => -Real.log (TemplateGluing.rootCollision H
        (countGraph (T n) H) (selectedRootSet A B)) / L n) atTop (𝓝 (h A))) := by
  obtain ⟨T, L, hpos, htop, hp, hused⟩ := almostEntropic_exists_used_table_sequence hh
  refine ⟨T, L, hused, hpos, htop, ?_, ?_⟩
  · simpa only [homCount_countGraph _ H hH hstar, QuasiUniformTable.projectionSupport_univ_card]
      using hp Finset.univ
  · intro A B
    simpa only [neg_log_count_rootCollision _ H hH hstar] using hp A

/-- The density construction realizes h_A and arbitrary alphabet excess b_i.
No table-realization or host-realization assumption is an external input. -/
theorem almostEntropic_exists_density_host_limits {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      Tendsto (fun n => -Real.log (homDensity H (canonicalDensityHost (T n) H)) / L n)
        atTop (𝓝 (∑ i, (h {i} + b i))) ∧
      (∀ A B, Tendsto (fun n => Real.log (TemplateGluing.rootSecondMoment H
        (canonicalDensityHost (T n) H) (selectedRootSet A B)) / L n)
          atTop (𝓝 ((∑ i : A, (h {i.1} + b i.1)) - h A))) := by
  obtain ⟨T, L, hpos, htop, hp, ha, _⟩ := almostEntropic_exists_padded_table_sequence hh b hb
  exact ⟨T, L, hpos, htop, density_mass_tendsto htop ha H hH hstar,
    density_q_tendsto htop hp ha H hH hstar⟩

#print axioms almostEntropic_exists_count_host_limits
#print axioms almostEntropic_exists_density_host_limits
#print axioms canonicalDensity_commonMoment

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles
