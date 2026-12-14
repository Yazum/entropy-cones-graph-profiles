import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyDefinitions
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The closure of finite entropy vectors is already a closed convex cone

A common rare switch records either an off symbol in every coordinate or an
independent concatenation of the original variables. This is an actual finite
probability construction; no closure or entropy-cone theorem is an assumption.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

@[simp] theorem finitePushforward_id (w : Ω → ℝ) : finitePushforward w id = w := by
  funext x
  simpa only [finitePushforward, id_eq] using Fintype.sum_ite_eq' x w

theorem finiteEntropy_pushforward_injective [Nonempty Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) {X : Ω → Ξ} (hX : Function.Injective X) :
    finiteEntropy (finitePushforward w X) = finiteEntropy w := by
  obtain ⟨Y, hY⟩ := hX.hasLeftInverse
  apply le_antisymm (finiteEntropy_pushforward_le hw X)
  have hb := finiteEntropy_pushforward_le (finitePushforward_nonneg hw X) Y
  rw [finitePushforward_comp] at hb
  have heq : Y ∘ X = id := funext hY
  simpa only [heq, finitePushforward_id] using hb

/-- A common switch, with a recorded off symbol. -/
def gatedWeight (q : ℝ) (w : Ω → ℝ) : Option Ω → ℝ
  | none => 1 - q
  | some x => q * w x

omit [Fintype Ω] in
theorem gatedWeight_nonneg {q : ℝ} {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ x, 0 ≤ gatedWeight q w x := by
  intro x
  cases x with
  | none => exact sub_nonneg.mpr hq1
  | some x => exact mul_nonneg hq0 (hw x)

@[simp] theorem sum_gatedWeight (q : ℝ) (w : Ω → ℝ) (hwsum : ∑ x, w x = 1) :
    ∑ x, gatedWeight q w x = 1 := by
  simp [gatedWeight, ← Finset.mul_sum, hwsum]

theorem finiteEntropy_gatedWeight (q : ℝ) (w : Ω → ℝ) (hwsum : ∑ x, w x = 1) :
    finiteEntropy (gatedWeight q w) = Real.binEntropy q + q * finiteEntropy w := by
  simp only [finiteEntropy, Fintype.sum_option, gatedWeight, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hwsum, one_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

omit [Fintype Ξ] in
theorem finitePushforward_gatedWeight (q : ℝ) (w : Ω → ℝ) (X : Ω → Ξ) :
    finitePushforward (gatedWeight q w) (Option.map X) =
      gatedWeight q (finitePushforward w X) := by
  funext z
  cases z <;> simp [finitePushforward, gatedWeight, Finset.mul_sum, mul_ite]

/-- Distribute a recorded switch across all coordinates. -/
def optionTupleMap {J : Type*} {α : J → Type*} (z : Option (∀ i, α i)) :
    ∀ i, Option (α i) := fun i => z.map (fun x => x i)

theorem optionTupleMap_injective {J : Type*} [Nonempty J] {α : J → Type*} :
    Function.Injective (@optionTupleMap J α) := by
  intro z z' hz
  cases z with
  | none =>
    cases z' with
    | none => rfl
    | some y =>
      have hh := congrFun hz (Classical.arbitrary J)
      simp [optionTupleMap] at hh
  | some x =>
    cases z' with
    | none =>
      have hh := congrFun hz (Classical.arbitrary J)
      simp [optionTupleMap] at hh
    | some y =>
      congr 1
      funext i
      simpa [optionTupleMap] using congrFun hz i

/-- The switched marginal is an injective relabeling of the switched old
marginal whenever at least one coordinate is observed. -/
theorem marginalWeight_gatedWeight {α : I → Type*} [∀ i, Fintype (α i)]
    (q : ℝ) (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) :
    finitePushforward (gatedWeight q (marginalWeight w X A)) optionTupleMap =
      marginalWeight (gatedWeight q w) (fun z i => z.map (fun x => X x i)) A := by
  unfold marginalWeight
  rw [← finitePushforward_gatedWeight, finitePushforward_comp]
  congr 1
  funext z
  cases z <;> rfl

/-- The exact entropy vector obtained from the common switch. -/
def gatedEntropyVector (q : ℝ) (h : Finset I → ℝ) (A : Finset I) : ℝ :=
  if A = ∅ then 0 else Real.binEntropy q + q * h A

theorem entropyVector_gatedWeight {α : I → Type*} [∀ i, Fintype (α i)]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1) (X : Ω → ∀ i, α i) :
    entropyVector (gatedWeight q w) (fun z i => z.map (fun x => X x i)) =
      gatedEntropyVector q (entropyVector w X) := by
  funext A
  by_cases hA : A = ∅
  · subst A
    rw [entropyVector_empty _ (sum_gatedWeight q w hwsum)]
    simp [gatedEntropyVector]
  · have hA' : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    letI : Nonempty A := by obtain ⟨i, hi⟩ := hA'; exact ⟨⟨i, hi⟩⟩
    simp only [gatedEntropyVector, if_neg hA]
    unfold entropyVector
    rw [← marginalWeight_gatedWeight]
    rw [finiteEntropy_pushforward_injective
      (gatedWeight_nonneg (marginalWeight_nonneg hw X A) hq0 hq1) optionTupleMap_injective]
    exact finiteEntropy_gatedWeight q _ (by simpa using hwsum)

theorem gatedEntropyVector_mem_entropic {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    gatedEntropyVector q h ∈ EntropicVectors I := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  refine ⟨Option Ω, inferInstance, (fun i => Option (α i)), (fun _ => inferInstance),
    gatedWeight q w, (fun z i => z.map (fun x => X x i)),
    gatedWeight_nonneg hw hq0 hq1, sum_gatedWeight q w hwsum, ?_⟩
  exact (entropyVector_gatedWeight hq0 hq1 w hw hwsum X).symm

theorem entropicVectors_nat_smul {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) (n : ℕ) : (n : ℝ) • h ∈ EntropicVectors I := by
  induction n with
  | zero => simpa using zero_mem_entropicVectors I
  | succ n ih =>
    simpa only [Nat.cast_succ, add_smul, one_smul] using entropicVectors_add ih hh

/-- Rare switches applied to longer independent concatenations converge to
any nonnegative scalar multiple of an exact entropy vector. -/
theorem entropic_smul_mem_closure {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) {c : ℝ} (hc : 0 ≤ c) :
    c • h ∈ closure (EntropicVectors I) := by
  let f : ℕ → Finset I → ℝ := fun n => gatedEntropyVector (c / (n : ℝ)) ((n : ℝ) • h)
  have hbin : Tendsto (fun n : ℕ => Real.binEntropy (c / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.binEntropy_continuous.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat c)
  have hlim : Tendsto f atTop (𝓝 (c • h)) := by
    apply tendsto_pi_nhds.mpr
    intro A
    by_cases hA : A = ∅
    · subst A
      simpa only [f, gatedEntropyVector, if_pos rfl, Pi.smul_apply, smul_eq_mul,
        entropic_empty hh, mul_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    · have hlimA : Tendsto (fun n : ℕ => Real.binEntropy (c / (n : ℝ)) + c * h A)
          atTop (𝓝 (c * h A)) := by simpa using hbin.add_const (c * h A)
      apply hlimA.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      simp only [f, gatedEntropyVector, if_neg hA, Pi.smul_apply, smul_eq_mul]
      field_simp
  have hmem : ∀ᶠ n in atTop, f n ∈ EntropicVectors I := by
    obtain ⟨N, hN⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos N) hn)
    have hcn : c ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast (Nat.le_of_succ_le hn))
    exact gatedEntropyVector_mem_entropic (entropicVectors_nat_smul hh n)
      (div_nonneg hc hnpos.le) ((div_le_one hnpos).mpr hcn)
  exact mem_closure_of_tendsto hlim hmem

theorem closure_entropic_add {I : Type} {h g : Finset I → ℝ}
    (hh : h ∈ closure (EntropicVectors I)) (hg : g ∈ closure (EntropicVectors I)) :
    h + g ∈ closure (EntropicVectors I) :=
  map_mem_closure₂ continuous_add hh hg (fun _ hx _ hy => entropicVectors_add hx hy)

theorem closure_entropic_smul {I : Type} {h : Finset I → ℝ} {c : ℝ}
    (hh : h ∈ closure (EntropicVectors I)) (hc : 0 ≤ c) :
    c • h ∈ closure (EntropicVectors I) := by
  have hm : c • h ∈ closure (closure (EntropicVectors I)) :=
    map_mem_closure (continuous_const_smul c) hh (fun _ hx => entropic_smul_mem_closure hx hc)
  simpa only [closure_closure] using hm

/-- The manuscript's closed conic hull agrees with the closure convention in
Matúš--Csirmaz and Matúš/Chan--Grant. This bridge is proved locally, without
using either of the two approved external theorem parameters. -/
theorem almostEntropicCone_eq_closure (I : Type) :
    (almostEntropicCone I : Set (Finset I → ℝ)) = closure (EntropicVectors I) := by
  apply Set.Subset.antisymm
  · apply closure_minimal ?_ isClosed_closure
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh => exact subset_closure hh
    | zero => exact subset_closure (zero_mem_entropicVectors I)
    | add h g _ _ hh hg => exact closure_entropic_add hh hg
    | smul c h _ hh => exact closure_entropic_smul hh c.property
  · exact closure_minimal (entropicVectors_subset_almostEntropicCone I)
      (almostEntropicCone_isClosed I)

#print axioms entropyVector_gatedWeight
#print axioms entropic_smul_mem_closure
#print axioms almostEntropicCone_eq_closure

end

end EntropyConesInGraphHomomorphismProfiles
