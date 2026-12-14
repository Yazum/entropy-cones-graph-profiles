import Papers.EntropyConesInGraphHomomorphismProfiles.RandomGraphCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting independent binary coordinate fibers

Finite subsets model independent fair bits. Restrictions to fibers form an
actual equivalence, so all probability products below are counting identities.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {E T : Type*}

noncomputable def fiberSubsetsEquiv (q : E → T) :
    Set E ≃ (∀ t, Set {e : E // q e = t}) where
  toFun s t := {e | e.val ∈ s}
  invFun s := {e | (⟨e, rfl⟩ : {x : E // q x = q e}) ∈ s (q e)}
  left_inv _ := rfl
  right_inv s := by
    funext t
    ext e
    obtain ⟨e, he⟩ := e
    subst t
    rfl

noncomputable def fiberConstrainedEquiv (q : E → T)
    (P : ∀ t, Set {e : E // q e = t} → Prop) :
    {s : Set E // ∀ t, P t (fiberSubsetsEquiv q s t)} ≃
      (∀ t, {s : Set {e : E // q e = t} // P t s}) where
  toFun s t := ⟨fiberSubsetsEquiv q s.val t, s.property t⟩
  invFun s := ⟨(fiberSubsetsEquiv q).symm (fun t => (s t).val), by
    intro t
    simpa only [Equiv.apply_symm_apply] using (s t).property⟩
  left_inv s := Subtype.ext ((fiberSubsetsEquiv q).symm_apply_apply s.val)
  right_inv s := by
    funext t
    apply Subtype.ext
    exact congrFun ((fiberSubsetsEquiv q).apply_symm_apply (fun t => (s t).val)) t

theorem card_fiber_constrained [Fintype T] (q : E → T)
    (P : ∀ t, Set {e : E // q e = t} → Prop) :
    Nat.card {s : Set E // ∀ t, P t (fiberSubsetsEquiv q s t)} =
      ∏ t, Nat.card {s : Set {e : E // q e = t} // P t s} := by
  rw [Nat.card_congr (fiberConstrainedEquiv q P), Nat.card_pi]

noncomputable def subsetProbability (P : Set E → Prop) : ℝ :=
  (Nat.card {s : Set E // P s} : ℝ) / (2 : ℝ) ^ Nat.card E

theorem subsetProbability_fibers [Finite E] [Fintype T] (q : E → T)
    (P : ∀ t, Set {e : E // q e = t} → Prop) :
    subsetProbability (fun s => ∀ t, P t (fiberSubsetsEquiv q s t)) =
      ∏ t, subsetProbability (P t) := by
  have hcard : Nat.card E = ∑ t, Nat.card {e : E // q e = t} := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv q)).symm
  simp only [subsetProbability, card_fiber_constrained, Nat.cast_prod, hcard,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- A subset is closed toward one distinguished coordinate if selecting any
coordinate forces the distinguished one to be selected. -/
def RootClosed (a : E) (s : Set E) : Prop := ∀ x ∈ s, a ∈ s

noncomputable def rootClosedEquiv (a : E) :
    {s : Set E // RootClosed a s} ≃ Unit ⊕ {s : Set E // a ∈ s} where
  toFun s := if h : a ∈ s.val then Sum.inr ⟨s.val, h⟩ else Sum.inl Unit.unit
  invFun s := match s with
    | Sum.inl _ => ⟨∅, by simp [RootClosed]⟩
    | Sum.inr t => ⟨t.val, fun _ _ => t.property⟩
  left_inv s := by
    by_cases ha : a ∈ s.val
    · simp only [dif_pos ha]
    · simp only [dif_neg ha]
      apply Subtype.ext
      symm
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ha (s.property x hx)
  right_inv s := by
    cases s with
    | inl u =>
      cases u
      simp
    | inr s => simp only [dif_pos s.property]

theorem card_rootClosed [Finite E] (a : E) :
    Nat.card {s : Set E // RootClosed a s} = 1 + 2 ^ (Nat.card E - 1) := by
  have hcontains : Nat.card {s : Set E // a ∈ s} = 2 ^ (Nat.card E - 1) := by
    simpa only [PatternAgreement, Set.mem_singleton_iff, forall_eq, Set.mem_univ, iff_true,
      Set.ncard_singleton] using card_matchingSubsets ({a} : Set E) Set.univ
  rw [Nat.card_congr (rootClosedEquiv a), Nat.card_sum, Nat.card_unique, hcontains]

theorem subsetProbability_empty :
    subsetProbability (fun s : Set E => s = ∅) = ((2 : ℝ) ^ Nat.card E)⁻¹ := by
  have hc : Nat.card {s : Set E // s = ∅} = 1 := by
    exact Nat.card_unique
  simp only [subsetProbability, hc, Nat.cast_one, one_div]

theorem subsetProbability_rootClosed [Finite E] (a : E) :
    subsetProbability (RootClosed a) = (1 / 2 : ℝ) + ((2 : ℝ) ^ Nat.card E)⁻¹ := by
  letI : Nonempty E := ⟨a⟩
  have hn : 1 ≤ Nat.card E := Nat.card_pos (α := E)
  have hp : (2 : ℝ) ^ Nat.card E = 2 * (2 : ℝ) ^ (Nat.card E - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ, mul_comm]
  rw [subsetProbability, card_rootClosed]
  push_cast
  rw [hp]
  field_simp
  ring

theorem subsetProbability_rootClosed_le_three_quarters [Finite E]
    (a : E) (hcard : 2 ≤ Nat.card E) :
    subsetProbability (RootClosed a) ≤ (3 / 4 : ℝ) := by
  rw [subsetProbability_rootClosed]
  have hp : (4 : ℝ) ≤ 2 ^ Nat.card E := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard
  have hi : ((2 : ℝ) ^ Nat.card E)⁻¹ ≤ (1 / 4 : ℝ) := by
    simpa only [one_div] using
      (inv_le_inv₀ (by positivity : 0 < (2 : ℝ) ^ Nat.card E) (by norm_num : (0 : ℝ) < 4)).mpr hp
  linarith

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

