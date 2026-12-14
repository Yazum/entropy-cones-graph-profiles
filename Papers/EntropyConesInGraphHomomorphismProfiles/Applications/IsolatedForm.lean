import Papers.RealElimination.RealStationary
import Papers.RealElimination.RealForm
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial equations with arbitrary real coefficients

The penalized minimum method used in the comparison paper only needs a degree
bound here. No arithmetic height bound is imposed on the coefficients.
-/

open RealElimination.RealFormula
namespace EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
noncomputable section

/-- Degree-bounded real linear combinations of words. -/
inductive Expansion (I : Type) : ℕ → ((I → ℝ) → ℝ) → Prop
  | atom (w : List I) : Expansion I w.length (word w)
  | scale {n f} (c : ℝ) : Expansion I n f → Expansion I n (fun x => c * f x)
  | add {n f g} : Expansion I n f → Expansion I n g → Expansion I n (fun x => f x + g x)
  | mono {n m f} : Expansion I n f → n ≤ m → Expansion I m f

namespace Expansion

variable {I : Type} {d e : ℕ} {f g : (I → ℝ) → ℝ}

theorem constant (c : ℝ) : Expansion I d (fun _ => c) := by
  simpa [word] using (Expansion.scale c (Expansion.atom (I := I) [])).mono (Nat.zero_le d)

theorem coord (i : I) : Expansion I 1 (fun x => x i) := by
  have he : word [i] = (fun x => x i) := by funext x; simp [word]
  rw [← he]
  exact Expansion.atom [i]

theorem shift (h : Expansion I d f) (w : List I) :
    Expansion I (w.length + d) (fun x => word w x * f x) := by
  induction h with
  | atom v =>
    have ha : (fun x => word w x * word v x) = word (w ++ v) := by
      funext x
      simp [word]
    rw [ha,← List.length_append]
    exact .atom _
  | scale c _ ih => simpa only [mul_left_comm (word w _) c] using Expansion.scale c ih
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | mono _ he ih => exact ih.mono (Nat.add_le_add_left he _)

theorem mul (h : Expansion I d f) (k : Expansion I e g) :
    Expansion I (d + e) (fun x => f x * g x) := by
  induction h with
  | atom w => exact k.shift w
  | scale c _ ih => simpa only [mul_assoc] using Expansion.scale c ih
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh
  | mono _ he ih => exact ih.mono (Nat.add_le_add_right he _)

theorem polynomial (p : MvPolynomial I ℝ) :
    ∃ d, Expansion I d (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simpa only [MvPolynomial.eval_C] using (constant (I := I) (d := 0) c)⟩
  | add p q ih jh =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨e,k⟩ := jh
    refine ⟨max d e,?_⟩
    simp only [map_add]
    exact (h.mono (le_max_left _ _)).add (k.mono (le_max_right _ _))
  | mul_X p i ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨d+1,?_⟩
    simp only [map_mul,MvPolynomial.eval_X]
    exact h.mul (coord i)

theorem continuous (h : Expansion I d f) : Continuous f := by
  induction h with
  | atom w =>
    induction w with
    | nil => simpa [word] using (continuous_const : Continuous (fun _ : I → ℝ => (1:ℝ)))
    | cons i w ih => simpa [word] using (continuous_apply i).mul ih
  | scale _ _ ih => exact continuous_const.mul ih
  | add _ _ ih jh => exact ih.add jh
  | mono _ _ ih => exact ih

variable [DecidableEq I]

theorem gradient (h : Expansion I d f) (i : I) :
    ∃ g, Expansion I d g ∧ ∀ x, HasDerivAt (fun t => f (vary x i t)) (g x) 0 := by
  induction h with
  | atom w =>
    induction w with
    | nil =>
      refine ⟨_,constant 0,fun x => ?_⟩
      simpa only [word,List.map_nil,List.prod_nil] using hasDerivAt_const (0:ℝ) (1:ℝ)
    | cons j w ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      have hl := (Expansion.scale (if j = i then 1 else 0) (Expansion.atom w)).mono
        (Nat.le_succ _)
      have hr : Expansion I (w.length+1) (fun x => x j * g x) := by
        simpa only [add_comm] using (coord j).mul hg
      refine ⟨_,hl.add hr,fun x => ?_⟩
      simpa [word] using (vary_deriv x i j).mul (hg' x)
  | scale c _ ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    exact ⟨_,Expansion.scale c hg,fun x => (hg' x).const_mul c⟩
  | add _ _ ih jh =>
    obtain ⟨g,hg,hg'⟩ := ih
    obtain ⟨q,hq,hq'⟩ := jh
    exact ⟨_,hg.add hq,fun x => (hg' x).add (hq' x)⟩
  | mono _ hd ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    exact ⟨g,hg.mono hd,hg'⟩

end Expansion
end
end EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
