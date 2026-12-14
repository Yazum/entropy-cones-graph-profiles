import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Subperm

/-! # Lists of bounded length and a high multiplicity coordinate -/

open Finset
namespace RealElimination.RealFormula

variable (I : Type) [Fintype I] [DecidableEq I]

def words : ℕ → Finset (List I)
  | 0 => {[]}
  | L + 1 => insert [] ((univ ×ˢ words L).image fun t : I × List I => t.1 :: t.2)

theorem words_mem (L : ℕ) (w : List I) : w ∈ words I L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ L ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words,ih]

theorem words_card (L : ℕ) : (words I L).card ≤ (Fintype.card I + 1)^L := by
  induction L with
  | zero => simp [words]
  | succ L ih =>
    rw [words,pow_succ',Nat.add_mul,Nat.one_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (Nat.one_le_pow _ _ (by omega)))
    refine card_image_le.trans ?_
    rw [card_product,card_univ]
    exact Nat.mul_le_mul_left _ ih

theorem long_split (d : ℕ) (w : List I) (h : Fintype.card I * d < w.length) :
    ∃ (i : I) (v : List I), w.Perm (List.replicate d i ++ v) := by
  have hex : ∃ i, d ≤ w.count i := by
    by_contra! hn
    have hs : ∑ i : I, w.count i = w.length := by
      simpa using Multiset.sum_count_eq_card (m := (w : Multiset I)) (s := univ)
        (fun i _ => mem_univ i)
    have ht := Finset.sum_le_sum (s := univ) (fun i _ => (hn i).le)
    rw [hs,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at ht
    exact h.not_ge ht
  obtain ⟨i,hi⟩ := hex
  have hp : (List.replicate d i).Subperm w := by
    apply List.subperm_iff_count.mpr
    intro j
    by_cases hj : j = i
    · subst j; simpa using hi
    · rw [List.count_eq_zero_of_not_mem (by simp [hj])]
      exact Nat.zero_le _
  obtain ⟨l,hl,hs⟩ := List.subperm_iff.mp hp
  obtain ⟨v,hv⟩ := hs.exists_perm_append
  exact ⟨i,v,hl.symm.trans hv⟩

end RealElimination.RealFormula
