import Papers.EntropyConesInGraphHomomorphismProfiles.RelativeEntropyLaws
import Mathlib.Topology.Sequences

/-! # Removing vanishing coordinate errors inside a closed set -/

open scoped Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

/-- A bounded sequence of actual witnesses in a closed set yields a witness
with the constant-over-copy-count errors removed. No cone hypothesis is hidden
in this compactness lemma. -/
theorem closedSet_box_limit {J : Type*} [Fintype J]
    {C : Set (J → ℝ)} (hC : IsClosed C) (l u a b : J → ℝ)
    (hwitness : ∀ n : ℕ, ∃ x ∈ C, ∀ j,
      l j - a j / ((n : ℝ) + 1) ≤ x j ∧ x j ≤ u j + b j / ((n : ℝ) + 1)) :
    ∃ x ∈ C, ∀ j, l j ≤ x j ∧ x j ≤ u j := by
  classical
  choose x hx hbounds using hwitness
  have hdiv (c : ℝ) (n : ℕ) : c / ((n : ℝ) + 1) ≤ |c| :=
    (div_le_div_of_nonneg_right (le_abs_self c) (by positivity)).trans
      (div_le_self (abs_nonneg c) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith))
  have hcompact : IsCompact (Set.Icc (fun j => l j - |a j|) (fun j => u j + |b j|)) := isCompact_Icc
  have hmem (n : ℕ) : x n ∈ Set.Icc (fun j => l j - |a j|) (fun j => u j + |b j|) := by
    constructor <;> intro j
    · exact (sub_le_sub_left (hdiv (a j) n) (l j)).trans (hbounds n j).1
    · exact (hbounds n j).2.trans (add_le_add le_rfl (hdiv (b j) n))
  obtain ⟨z, _, φ, hφ, hz⟩ := hcompact.tendsto_subseq hmem
  refine ⟨z, hC.mem_of_tendsto hz (Eventually.of_forall fun n => hx (φ n)), ?_⟩
  have hsmall (c : ℝ) : Tendsto (fun n : ℕ => c / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
    have hh := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c).comp hφ.tendsto_atTop
    simpa only [Function.comp_def, mul_zero, mul_one_div] using hh
  intro j
  have hj := (continuous_apply j).tendsto z |>.comp hz
  constructor
  · have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => l j) atTop (𝓝 (l j))).sub (hsmall (a j))
    have hh := le_of_tendsto_of_tendsto' hl hj (fun n => (hbounds (φ n) j).1)
    simpa only [sub_zero] using hh
  · have hu := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u j) atTop (𝓝 (u j))).add (hsmall (b j))
    have hh := le_of_tendsto_of_tendsto' hj hu (fun n => (hbounds (φ n) j).2)
    simpa only [add_zero] using hh

#print axioms closedSet_box_limit

end EntropyConesInGraphHomomorphismProfiles



