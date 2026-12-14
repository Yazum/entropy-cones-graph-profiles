import Papers.EntropyConesInGraphHomomorphismProfiles.BinaryCoordinateCounting
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Quot
import Mathlib.Tactic

/-! # Exact fair-bit probability of permutation-invariant subsets

Every cycle chooses one bit. The number of cycles is at most the number of
coordinates minus half the number moved. This is the automorphism part of
the random rigid-template argument at the coordinate level.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

noncomputable section

variable {E : Type*} [Fintype E]

abbrev CycleQuotient (σ : Equiv.Perm E) := Quotient (Equiv.Perm.SameCycle.setoid σ)

def cycleClass (σ : Equiv.Perm E) (x : E) : CycleQuotient σ := Quotient.mk _ x

instance cycleQuotientFintype (σ : Equiv.Perm E) : Fintype (CycleQuotient σ) :=
  Fintype.ofFinite _

def PermInvariant (σ : Equiv.Perm E) (s : Set E) : Prop := ∀ x, σ x ∈ s ↔ x ∈ s

omit [Fintype E] in
theorem cycleClass_apply (σ : Equiv.Perm E) (x : E) :
    cycleClass σ (σ x) = cycleClass σ x :=
  Quotient.sound ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl σ x))

omit [Fintype E] in
theorem invariant_mem_pow {σ : Equiv.Perm E} {s : Set E} (hs : PermInvariant σ s)
    (n : ℕ) (x : E) : (σ ^ n) x ∈ s ↔ x ∈ s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (hs ((σ ^ n) x)).trans ih

theorem invariant_mem_sameCycle {σ : Equiv.Perm E} {s : Set E} (hs : PermInvariant σ s)
    {x y : E} (hxy : σ.SameCycle x y) : x ∈ s ↔ y ∈ s := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  simpa only [hn] using (invariant_mem_pow hs n x).symm

def invariantSetsEquiv (σ : Equiv.Perm E) :
    {s : Set E // PermInvariant σ s} ≃ Set (CycleQuotient σ) where
  toFun s := Quotient.lift (fun x => x ∈ s.1)
    (fun _ _ h => propext (invariant_mem_sameCycle s.2 h))
  invFun t := ⟨(cycleClass σ) ⁻¹' t, fun x => by simp only [Set.mem_preimage, cycleClass_apply]⟩
  left_inv s := Subtype.ext rfl
  right_inv t := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => rfl

theorem card_invariantSets (σ : Equiv.Perm E) :
    Nat.card {s : Set E // PermInvariant σ s} = 2 ^ Nat.card (CycleQuotient σ) := by
  rw [Nat.card_congr (invariantSetsEquiv σ)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

theorem subsetProbability_invariant (σ : Equiv.Perm E) :
    subsetProbability (PermInvariant σ) =
      (2 : ℝ) ^ Nat.card (CycleQuotient σ) / (2 : ℝ) ^ Nat.card E := by
  rw [subsetProbability, card_invariantSets, Nat.cast_pow, Nat.cast_ofNat]

def FixedCycle (σ : Equiv.Perm E) (q : CycleQuotient σ) : Prop := σ q.out = q.out

def fixedCyclesEquiv (σ : Equiv.Perm E) :
    {q : CycleQuotient σ // FixedCycle σ q} ≃ {x : E // σ x = x} where
  toFun q := ⟨q.1.out, q.2⟩
  invFun x := ⟨cycleClass σ x.1,
    (Equiv.Perm.SameCycle.apply_eq_self_iff
      (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) x.1)).mpr x.2⟩
  left_inv q := Subtype.ext (Quotient.out_eq q.1)
  right_inv x := by
    apply Subtype.ext
    exact (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) x.1).eq_of_right x.2

omit [Fintype E] in
theorem cycleFiber_nonempty (σ : Equiv.Perm E) (q : CycleQuotient σ) :
    Nonempty {x : E // cycleClass σ x = q} :=
  ⟨⟨q.out, Quotient.out_eq q⟩⟩

theorem cycleFiber_card_ge_one (σ : Equiv.Perm E) (q : CycleQuotient σ) :
    1 ≤ Nat.card {x : E // cycleClass σ x = q} := by
  letI := cycleFiber_nonempty σ q
  exact Nat.card_pos

theorem cycleFiber_card_ge_two (σ : Equiv.Perm E) (q : CycleQuotient σ)
    (hq : ¬ FixedCycle σ q) : 2 ≤ Nat.card {x : E // cycleClass σ x = q} := by
  let a : {x : E // cycleClass σ x = q} := ⟨q.out, Quotient.out_eq q⟩
  let b : {x : E // cycleClass σ x = q} :=
    ⟨σ q.out, (cycleClass_apply σ q.out).trans (Quotient.out_eq q)⟩
  have hab : a ≠ b := by
    intro h
    exact hq (congrArg Subtype.val h).symm
  letI : Nontrivial {x : E // cycleClass σ x = q} := ⟨⟨a, b, hab⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem twice_cycleCount_le (σ : Equiv.Perm E) :
    2 * Nat.card (CycleQuotient σ) ≤ Nat.card E + Nat.card {x : E // σ x = x} := by
  have hsum : ∑ q : CycleQuotient σ, Nat.card {x : E // cycleClass σ x = q} = Nat.card E := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (cycleClass σ))
  have hfix : ∑ q : CycleQuotient σ, (if FixedCycle σ q then 1 else 0) =
      Nat.card {x : E // σ x = x} := by
    rw [← Nat.card_congr (fixedCyclesEquiv σ), Nat.card_eq_fintype_card]
    simp [Fintype.card_subtype, Finset.sum_boole]
  have hpoint (q : CycleQuotient σ) :
      2 ≤ Nat.card {x : E // cycleClass σ x = q} + (if FixedCycle σ q then 1 else 0) := by
    by_cases hq : FixedCycle σ q
    · simp only [if_pos hq]
      have hh := cycleFiber_card_ge_one σ q
      omega
    · simpa only [if_neg hq, add_zero] using cycleFiber_card_ge_two σ q hq
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hpoint q)
  rw [Finset.sum_add_distrib, hsum, hfix] at hh
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card, mul_comm] using hh

theorem moved_le_twice_cycleDeficit (σ : Equiv.Perm E) :
    Nat.card {x : E // σ x ≠ x} ≤ 2 * (Nat.card E - Nat.card (CycleQuotient σ)) := by
  have hm : Nat.card {x : E // σ x ≠ x} = Nat.card E - Nat.card {x : E // σ x = x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hf : Nat.card {x : E // σ x = x} ≤ Nat.card E :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hh := twice_cycleCount_le σ
  omega

end
end UniformRandomGraph

#print axioms UniformRandomGraph.card_invariantSets
#print axioms UniformRandomGraph.moved_le_twice_cycleDeficit

end EntropyConesInGraphHomomorphismProfiles

