import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Signed word expansions with simultaneous degree and size bounds -/

namespace RealElimination.RealFormula
noncomputable section

variable {I : Type}

def word (w : List I) (x : I → ℝ) : ℝ := (w.map x).prod

/-- A sum of at most b signed words, each of length at most d. -/
inductive Form (I : Type) : ℕ → ℕ → ((I → ℝ) → ℝ) → Prop
  | atom (w : List I) : Form I w.length 1 (word w)
  | zero : Form I 0 0 (fun _ => 0)
  | neg {d b f} : Form I d b f → Form I d b (fun x => -f x)
  | add {d b c f g} : Form I d b f → Form I d c g → Form I d (b+c) (fun x => f x + g x)
  | mono {d b d' b' f} : Form I d b f → d ≤ d' → b ≤ b' → Form I d' b' f

namespace Form
variable {d e b c : ℕ} {f g : (I → ℝ) → ℝ}

theorem shift (h : Form I d b f) (w : List I) :
    Form I (w.length+d) b (fun x => word w x * f x) := by
  induction h with
  | atom v =>
    have he : (fun x => word w x * word v x) = word (w ++ v) := by
      funext x
      simp [word]
    rw [he,← List.length_append]
    exact Form.atom _
  | zero => simpa using (Form.zero (I := I)).mono (Nat.zero_le w.length) le_rfl
  | neg _ ih => simpa only [mul_neg] using ih.neg
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | mono _ hd hb ih => exact ih.mono (Nat.add_le_add_left hd _) hb

theorem mul (h : Form I d b f) (j : Form I e c g) :
    Form I (d+e) (b*c) (fun x => f x * g x) := by
  induction h with
  | atom w => simpa only [one_mul] using j.shift w
  | zero => simp only [zero_add,zero_mul]; exact Form.zero.mono (Nat.zero_le _) le_rfl
  | neg _ ih => simpa only [neg_mul] using ih.neg
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh
  | mono _ hd hb ih => exact ih.mono (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hb)

theorem scale (h : Form I d b f) (k : ℕ) :
    Form I d (k*b) (fun x => (k:ℝ) * f x) := by
  induction k with
  | zero => simp only [Nat.cast_zero,zero_mul]; exact Form.zero.mono (Nat.zero_le _) le_rfl
  | succ k ih => simpa only [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul] using ih.add h

theorem sum {J : Type} (s : Finset J) (p : J → (I → ℝ) → ℝ)
    (h : ∀ i, Form I d b (p i)) :
    Form I d (s.card*b) (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul,Finset.sum_empty]
             exact Form.zero.mono (Nat.zero_le _) le_rfl
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Form
end
end RealElimination.RealFormula
