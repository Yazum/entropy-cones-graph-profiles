import Papers.RealElimination.RealMinimum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Coordinate derivatives at a global minimum of the penalized cost -/

namespace RealElimination.RealFormula

variable {I : Type} [DecidableEq I]

noncomputable def vary (x : I → ℝ) (i : I) (t : ℝ) (j : I) : ℝ :=
  x j + if j = i then t else 0

@[simp] theorem vary_zero (x : I → ℝ) (i : I) : vary x i 0 = x := by
  funext j
  simp [vary]

theorem vary_deriv (x : I → ℝ) (i j : I) :
    HasDerivAt (fun t => vary x i t j) (if j = i then 1 else 0) 0 := by
  by_cases h : j = i
  · subst j
    simp only [vary,if_true]
    exact (hasDerivAt_id' (0:ℝ)).const_add _
  simp only [vary,if_neg h,add_zero]
  exact hasDerivAt_const _ _

variable [Fintype I]

theorem pen_deriv (x : I → ℝ) (i : I) (D : ℕ) :
    HasDerivAt (fun t => pen D (vary x i t)) ((D:ℝ) * (x i)^(D-1)) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (vary_deriv x i j).fun_pow D)
  simpa [pen,mul_ite] using h

theorem stationary {f : (I → ℝ) → ℝ} {D : ℕ} (hD : 0 < D) {k : ℝ} {x : I → ℝ}
    (hmin : ∀ z, cost f D k x ≤ cost f D k z) (i : I) {a : ℝ}
    (ha : HasDerivAt (fun t => f (vary x i t)) a 0) :
    (D : ℝ) * (x i)^(D-1) + k * (2 * f x * a) = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  have hm : IsLocalMin (fun t => cost f (d+1) k (vary x i t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa only [vary_zero] using hmin (vary x i t)
  have h := hm.hasDerivAt_eq_zero
    (((ha.fun_pow 2).const_mul k).add (pen_deriv x i (d+1)))
  rw [add_comm]
  simpa using h

end RealElimination.RealFormula
