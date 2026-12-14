import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteUniformTables
import Papers.EntropyConesInGraphHomomorphismProfiles.EmpiricalApproximation
import Mathlib.Topology.Sequences
import Papers.EntropyConesInGraphHomomorphismProfiles.TableAlphabetPadding

/-!
# Quasi-uniform realization of every almost-entropic vector

The tables are actual finite subsets of finite products. Empirical type classes
supply the entropic case; a diagonal sequence supplies the closure, with one
common scale tending to infinity for all projections and all alphabets.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section



variable {I Ω : Type} [Fintype Ω] {α : I → Type} [∀ i, Fintype (α i)]

theorem entropyVector_singleton_eq [Nonempty Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (X : Ω → ∀ i, α i) (i : I) :
    entropyVector p X {i} = finiteEntropy (finitePushforward p (fun x => X x i)) := by
  let e : (∀ j : ({i} : Finset I), α j.1) → α i := fun y => y ⟨i, by simp⟩
  have he : Function.Injective e := by
    intro x y h
    funext j
    have hj : j = (⟨i, by simp⟩ : ({i} : Finset I)) := by
      apply Subtype.ext
      exact Finset.mem_singleton.mp j.2
    subst j
    exact h
  letI : Nonempty (∀ j : ({i} : Finset I), α j.1) :=
    ⟨restrictObservation X {i} (Classical.arbitrary Ω)⟩
  have hh := finiteEntropy_pushforward_injective
    (marginalWeight_nonneg hp X {i}) he
  unfold marginalWeight at hh
  rw [finitePushforward_comp] at hh
  exact hh.symm

/-- The concrete empirical type-class table of a finite real probability law. -/
def empiricalTable (p : Ω → ℝ) (X : Ω → ∀ i, α i) (n : ℕ) : QuasiUniformTable I :=
  typeClassTable (X ∘ approximationWord p n)

theorem empiricalTable_projection_tendsto [Nonempty Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (X : Ω → ∀ i, α i) (A : Finset I) :
    Tendsto (fun n => Real.log ((empiricalTable p X n).projectionSupport A).card /
      (Fintype.card (ApproximationPositions p n) : ℝ)) atTop (𝓝 (entropyVector p X A)) := by
  simp only [empiricalTable, typeClassTable_projectionSupport_card]
  exact approximationWord_log_typeClass_tendsto hp hsum (restrictObservation X A)

theorem empiricalTable_alphabet_tendsto [Nonempty Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (X : Ω → ∀ i, α i) (i : I) :
    Tendsto (fun n => Real.log (Fintype.card ((empiricalTable p X n).alphabet i)) /
      (Fintype.card (ApproximationPositions p n) : ℝ)) atTop (𝓝 (entropyVector p X {i})) := by
  rw [entropyVector_singleton_eq hp X i]
  exact approximationWord_log_typeClass_tendsto hp hsum (fun x => X x i)

omit [Fintype Ω] in
/-- Quasi-uniform realization for a genuinely entropic vector. -/
theorem entropic_exists_table_sequence {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      (∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
        atTop (𝓝 (h A))) ∧
      (∀ i, Tendsto (fun n => Real.log (Fintype.card ((T n).alphabet i)) / L n)
        atTop (𝓝 (h {i}))) := by
  obtain ⟨Ω, instΩ, α, instα, p, X, hp, hsum, rfl⟩ := hh
  letI := instΩ
  letI := instα
  haveI : Nonempty Ω := by
    by_contra hn
    haveI : IsEmpty Ω := not_nonempty_iff.mp hn
    simp at hsum
  refine ⟨empiricalTable p X, fun n => (Fintype.card (ApproximationPositions p n) : ℝ),
    ?_, approximationSize_tendsto hp hsum,
    empiricalTable_projection_tendsto hp hsum X, empiricalTable_alphabet_tendsto hp hsum X⟩
  intro n
  exact Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (ApproximationPositions p n))

omit [Fintype Ω] in
/-- Every almost-entropic vector is approached by actual quasi-uniform tables.
The common positive normalizing scales tend to infinity. -/
theorem almostEntropic_exists_table_sequence [Fintype I] {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      (∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
        atTop (𝓝 (h A))) ∧
      (∀ i, Tendsto (fun n => Real.log (Fintype.card ((T n).alphabet i)) / L n)
        atTop (𝓝 (h {i}))) := by
  have hh' : h ∈ closure (EntropicVectors I) := by
    simpa only [← almostEntropicCone_eq_closure] using hh
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.mp hh'
  choose T L hpos htop hproj halpha using fun n => entropic_exists_table_sequence (hu n)
  have hex (n : ℕ) : ∃ k,
      (n : ℝ) + 1 ≤ L n k ∧
      (∀ A, |Real.log ((T n k).projectionSupport A).card / L n k - u n A| <
        1 / ((n : ℝ) + 1)) ∧
      (∀ i, |Real.log (Fintype.card ((T n k).alphabet i)) / L n k - u n {i}| <
        1 / ((n : ℝ) + 1)) := by
    have heps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hS := (htop n).eventually (eventually_ge_atTop ((n : ℝ) + 1))
    have hP : ∀ᶠ k in atTop, ∀ A,
        |Real.log ((T n k).projectionSupport A).card / L n k - u n A| <
          1 / ((n : ℝ) + 1) := by
      apply eventually_all.mpr
      intro A
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hproj n A) _ heps)
    have hA : ∀ᶠ k in atTop, ∀ i,
        |Real.log (Fintype.card ((T n k).alphabet i)) / L n k - u n {i}| <
          1 / ((n : ℝ) + 1) := by
      apply eventually_all.mpr
      intro i
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (halpha n i) _ heps)
    exact (hS.and (hP.and hA)).exists
  choose k hkS hkP hkA using hex
  refine ⟨fun n => T n (k n), fun n => L n (k n), fun n => hpos n (k n),
    tendsto_atTop_mono hkS (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop), ?_, ?_⟩
  · intro A
    have he : Tendsto (fun n => Real.log ((T n (k n)).projectionSupport A).card /
        L n (k n) - u n A) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hkP n A).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hhA := (continuous_apply A).continuousAt.tendsto.comp hul
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add hhA
  · intro i
    have he : Tendsto (fun n => Real.log (Fintype.card ((T n (k n)).alphabet i)) /
        L n (k n) - u n {i}) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hkA n i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hhi := (continuous_apply ({i} : Finset I)).continuousAt.tendsto.comp hul
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add hhi

omit [Fintype Ω] in
/-- Full quasi-uniform table lemma, including arbitrary nonnegative excess
alphabet rates. Padding adds unused letters and preserves every support. -/
theorem almostEntropic_exists_padded_table_sequence [Fintype I] {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ (T : ℕ → QuasiUniformTable I) (L : ℕ → ℝ),
      (∀ n, 0 < L n) ∧ Tendsto L atTop atTop ∧
      (∀ A, Tendsto (fun n => Real.log ((T n).projectionSupport A).card / L n)
        atTop (𝓝 (h A))) ∧
      (∀ i, Tendsto (fun n => Real.log (Fintype.card ((T n).alphabet i)) / L n)
        atTop (𝓝 (h {i} + b i))) ∧
      (∀ n i, ((T n).projectionSupport {i}).card ≤ Fintype.card ((T n).alphabet i)) := by
  obtain ⟨T, L, hpos, htop, hproj, halpha⟩ := almostEntropic_exists_table_sequence hh
  let sizes (n : ℕ) (i : I) :=
    Nat.ceil ((Fintype.card ((T n).alphabet i) : ℝ) * Real.exp (L n * b i))
  have hsizes (n : ℕ) (i : I) : Fintype.card ((T n).alphabet i) ≤ sizes n i :=
    le_natCeil_mul_exp (hpos n).le (hb i)
  refine ⟨fun n => (T n).pad (sizes n), L, hpos, htop, ?_, ?_, ?_⟩
  · intro A
    simpa only [QuasiUniformTable.projectionSupport_pad_card] using hproj A
  · intro i
    simp only [QuasiUniformTable.pad_alphabet_card _ _ (hsizes _)]
    exact tendsto_log_natCeil_mul_exp_div (fun n => Fintype.card_pos)
      hpos htop (hb i) (halpha i)
  · intro n i
    exact QuasiUniformTable.projectionSupport_singleton_card_le _ _

#print axioms almostEntropic_exists_padded_table_sequence
#print axioms almostEntropic_exists_table_sequence

end

end EntropyConesInGraphHomomorphismProfiles



