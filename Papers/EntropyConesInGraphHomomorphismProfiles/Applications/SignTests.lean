import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.AmbientCharts
import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.IsolatedProjection
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Real polynomial sign tests and one equation per sign pattern -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section

open MvPolynomial
variable {I A : Type}

/-- A finite truth table of strict polynomial tests, with real coefficients.
Both signs may be queried, so equality is the conjunction of two negations. -/
def Semialgebraic (S : Set (I → ℝ)) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (P : A → MvPolynomial I ℝ) (accept : (A → Bool) → Prop),
    ∀ x, x ∈ S ↔ accept (fun a => decide (0 < eval x (P a)))

namespace SignTests

def condition {R : Type} [CommRing R] (b : Bool) (v z : R) :=
  if b then v * z^2 - 1 else v + z^2

theorem sign_iff (v : ℝ) (b : Bool) :
    decide (0 < v) = b ↔ ∃ z : ℝ, condition b v z = 0 := by
  cases b
  · simp only [decide_eq_false_iff_not, not_lt,condition,Bool.false_eq_true,↓reduceIte]
    constructor
    · intro h
      exact ⟨Real.sqrt (-v),by rw [Real.sq_sqrt (neg_nonneg.mpr h),add_neg_cancel]⟩
    rintro ⟨z,hz⟩
    linarith [sq_nonneg z]
  simp only [decide_eq_true_eq,condition,↓reduceIte]
  constructor
  · intro h
    exact ⟨Real.sqrt v⁻¹,by rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ h.ne',sub_self]⟩
  rintro ⟨z,hz⟩
  exact pos_of_mul_pos_left (by linarith : 0 < v*z^2) (sq_nonneg z)

theorem sum_sq_zero [Fintype A] (u : A → ℝ) :
    (∑ i, (u i)^2) = 0 ↔ ∀ i, u i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))]
  simp

theorem sign_vector (u : A → ℝ) (s : A → Bool) :
    (fun a => decide (0 < u a)) = s ↔ ∃ z : A → ℝ, ∀ a, condition (s a) (u a) (z a) = 0 := by
  rw [funext_iff]
  simp only [sign_iff]
  exact Classical.skolem

/-- A linear functional in the original coordinates, including any real
functional exposing a face, is a polynomial in those coordinates. -/
def linear [Fintype I] (a : I → ℝ) : MvPolynomial I ℝ := ∑ i, C (a i) * X i

theorem eval_linear [Fintype I] (a x : I → ℝ) :
    eval x (linear a) = ∑ i, a i * x i := by simp [linear]

theorem represent [Fintype I] (ell : (I → ℝ) →L[ℝ] ℝ) :
    ∃ p : MvPolynomial I ℝ, ∀ x, eval x p = ell x := by
  let e (i k : I) : ℝ := if k = i then 1 else 0
  refine ⟨linear (fun i => ell (e i)),fun x => ?_⟩
  have h : ∑ i, x i • e i = x := by funext k; simp [Finset.sum_apply,e]
  have h' := congrArg ell h
  rw [map_sum] at h'
  rw [eval_linear,← h']
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end SignTests

end
end EntropyConesInGraphHomomorphismProfiles.Applications
