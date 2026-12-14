import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEBasic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-! # Sign intervals cut out by finitely many specialized polynomials

Only the real roots of nonzero specializations are added to the endpoints.
Inside each gap all signs are fixed, including the identically zero signs.
-/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE

noncomputable section

open Polynomial

variable {I : Type}

def Stop (P : Finset (Param I)) (x : I → ℝ) (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ∃ q ∈ P, spec x q ≠ 0 ∧ (spec x q).eval t = 0

private theorem stop_gap (P : Finset (Param I)) (x : I → ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hn : ¬ Stop P x s) :
    ∃ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 ∧ b ∈ Set.Icc (-1 : ℝ) 1 ∧
      Stop P x a ∧ Stop P x b ∧ s ∈ Set.Ioo a b ∧ ∀ u ∈ Set.Ioo a b, ¬ Stop P x u := by
  classical
  let T : Finset ℝ := insert (-1) (insert 1 (P.biUnion fun q => (spec x q).roots.toFinset))
  have mem (u : ℝ) : u ∈ T ↔ Stop P x u := by
    simp only [T, Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset, mem_roots',
      IsRoot, Stop]
  let L := T.filter (· < s)
  let R := T.filter (s < ·)
  have hl : -1 ∈ L := Finset.mem_filter.mpr
    ⟨(mem _).mpr (.inl rfl), hs.1.lt_of_ne (fun h => hn (.inl h.symm))⟩
  have hr : 1 ∈ R := Finset.mem_filter.mpr
    ⟨(mem _).mpr (.inr (.inl rfl)), hs.2.lt_of_ne (fun h => hn (.inr (.inl h)))⟩
  let a := L.max' ⟨-1, hl⟩
  let b := R.min' ⟨1, hr⟩
  obtain ⟨ha, has⟩ : a ∈ T ∧ a < s := Finset.mem_filter.mp (L.max'_mem _)
  obtain ⟨hb, hsb⟩ : b ∈ T ∧ s < b := Finset.mem_filter.mp (R.min'_mem _)
  refine ⟨a, b, ⟨L.le_max' _ hl, has.le.trans hs.2⟩, ⟨hs.1.trans hsb.le, R.min'_le _ hr⟩,
    (mem _).mp ha, (mem _).mp hb, ⟨has, hsb⟩, ?_⟩
  intro u hu h
  have ht := (mem _).mpr h
  rcases lt_trichotomy u s with hlt | rfl | hgt
  · exact hu.1.not_ge (L.le_max' _ (Finset.mem_filter.mpr ⟨ht, hlt⟩))
  · exact hn h
  · exact hu.2.not_ge (R.min'_le _ (Finset.mem_filter.mpr ⟨ht, hgt⟩))

private theorem nonneg_of_root_free (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Set.Ioo a b, p.eval u ≠ 0) : 0 ≤ p.eval a * p.eval b := by
  by_contra! hn
  rcases mul_neg_iff.mp hn with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨u, hu, he⟩ := intermediate_value_Ioo' hab p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb, ha⟩)
    exact h u hu he
  · obtain ⟨u, hu, he⟩ := intermediate_value_Ioo hab p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha, hb⟩)
    exact h u hu he

private theorem same_in_gap (p : Polynomial ℝ) {a b s u : ℝ}
    (h : ∀ v ∈ Set.Ioo a b, p.eval v ≠ 0) (hs : s ∈ Set.Ioo a b) (hu : u ∈ Set.Ioo a b) :
    Same (p.eval s) (p.eval u) := by
  have hmul : 0 ≤ p.eval s * p.eval u := by
    rcases le_total s u with hsu | hus
    · exact nonneg_of_root_free p hsu (fun v hv =>
        h v ⟨hs.1.trans hv.1, hv.2.trans hu.2⟩)
    rw [mul_comm]
    exact nonneg_of_root_free p hus (fun v hv =>
      h v ⟨hu.1.trans hv.1, hv.2.trans hs.2⟩)
  have hpos := hmul.lt_of_ne (mul_ne_zero (h s hs) (h u hu)).symm
  refine ⟨iff_of_false (h s hs) (h u hu), ?_⟩
  rcases mul_pos_iff.mp hpos with ⟨hs', hu'⟩ | ⟨hs', hu'⟩
  · exact iff_of_true hs' hu'
  · exact iff_of_false hs'.not_gt hu'.not_gt

theorem partition (P : Finset (Param I)) (x : I → ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hn : ¬ Stop P x s) :
    ∃ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 ∧ b ∈ Set.Icc (-1 : ℝ) 1 ∧
      Stop P x a ∧ Stop P x b ∧ s ∈ Set.Ioo a b ∧
      (∀ u ∈ Set.Ioo a b, Agree P x x s u) ∧
      (∀ q ∈ P, 0 ≤ (spec x q).eval a * (spec x q).eval b) := by
  obtain ⟨a, b, ha, hb, hsa, hsb, h, hgap⟩ := stop_gap P x hs hn
  have hfree (q : Param I) (hq : q ∈ P) (hne : spec x q ≠ 0) (u : ℝ)
      (hu : u ∈ Set.Ioo a b) : (spec x q).eval u ≠ 0 :=
    fun he => hgap u hu (.inr (.inr ⟨q, hq, hne, he⟩))
  refine ⟨a, b, ha, hb, hsa, hsb, h, ?_, ?_⟩
  · intro u hu q hq
    by_cases he : spec x q = 0
    · rw [he, eval_zero, eval_zero]
    exact same_in_gap _ (hfree q hq he) h hu
  intro q hq
  by_cases he : spec x q = 0
  · simp [he]
  exact nonneg_of_root_free _ (h.1.trans h.2).le (hfree q hq he)

end

#print axioms partition

end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
