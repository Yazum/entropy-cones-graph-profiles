import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.SignProjection
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Auxiliary
import Mathlib.Analysis.Matrix.Order

/-! # Encoding an affine semidefinite lift by finitely many polynomial tests

For the lift obstruction in §6 we add a square real Gram factor to the
witness variables. The factor may be singular. All variables occur in a
single existential block, so no elimination of matrix variables is needed.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
noncomputable section
open Applications

variable {I : Type} [Fintype I]

/-- The affine symmetric matrix description in §6, of arbitrary finite
size and with any finite number of auxiliary real variables. -/
def SemidefiniteLift (S : Set (I → ℝ)) : Prop :=
  ∃ (N J : Type) (_ : Fintype N) (_ : Fintype J)
    (A₀ : Matrix N N ℝ) (A : I → Matrix N N ℝ) (B : J → Matrix N N ℝ),
    A₀.IsSymm ∧ (∀ i, (A i).IsSymm) ∧ (∀ j, (B j).IsSymm) ∧
    ∀ x, x ∈ S ↔ ∃ z : J → ℝ,
      (A₀ + (∑ i, x i • A i) + ∑ j, z j • B j).PosSemidef

namespace Gram
open MvPolynomial

variable {N J : Type} [Fintype N] [Fintype J]

open scoped MatrixOrder in
theorem factor (M : Matrix N N ℝ) :
    M.PosSemidef ↔ ∃ Y : Matrix N N ℝ, M = Y.transpose * Y := by
  rw [← Matrix.nonneg_iff_posSemidef,CStarAlgebra.nonneg_iff_eq_star_mul_self]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]

variable (A₀ : Matrix N N ℝ) (A : I → Matrix N N ℝ) (B : J → Matrix N N ℝ)

/-- Entry of the difference between the affine pencil and the Gram matrix. -/
def entry (a b : N) : MvPolynomial (I ⊕ (J ⊕ (N × N))) ℝ :=
  C (A₀ a b) + (∑ i, X (Sum.inl i) * C (A i a b)) +
    (∑ j, X (Sum.inr (Sum.inl j)) * C (B j a b)) -
    ∑ n, X (Sum.inr (Sum.inr (n,a))) * X (Sum.inr (Sum.inr (n,b)))

def relation : Set (I ⊕ (J ⊕ (N × N)) → ℝ) :=
  {v | ∀ a b, eval v (entry A₀ A B a b) = 0}

theorem polynomial : Semialgebraic (relation A₀ A B) := by
  refine ⟨N × N,inferInstance,fun p => (entry A₀ A B p.1 p.2)^2,
    fun r => ∀ a b, r (a,b) = false,fun v => ?_⟩
  simp only [relation,Set.mem_setOf_eq,map_pow,decide_eq_false_iff_not,not_lt]
  exact ⟨fun h a b => by simp [h],fun h a b => sq_eq_zero_iff.mp
    (le_antisymm (h a b) (sq_nonneg _))⟩

theorem relation_iff (x : I → ℝ) (w : J ⊕ (N × N) → ℝ) :
    Sum.elim x w ∈ relation A₀ A B ↔
      A₀ + (∑ i, x i • A i) + (∑ j, w (Sum.inl j) • B j) =
        let Y := Matrix.of fun a b : N => w (Sum.inr (a,b))
        Y.transpose * Y := by
  rw [← Matrix.ext_iff]
  simp [relation,entry,Matrix.sum_apply,Matrix.mul_apply,sub_eq_zero]

theorem existence (x : I → ℝ) :
    (∃ z : J → ℝ, (A₀ + (∑ i, x i • A i) + ∑ j, z j • B j).PosSemidef) ↔
      ∃ w : J ⊕ (N × N) → ℝ, Sum.elim x w ∈ relation A₀ A B := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨Y,hY⟩ := (factor _).mp h
    exact ⟨Sum.elim z (fun p => Y p.1 p.2),(relation_iff A₀ A B x _).mpr hY⟩
  rintro ⟨w,hw⟩
  exact ⟨fun j => w (Sum.inl j),(factor _).mpr
    ⟨Matrix.of fun a b : N => w (Sum.inr (a,b)),(relation_iff A₀ A B x w).mp hw⟩⟩

end Gram

theorem SemidefiniteLift.auxiliary {S : Set (I → ℝ)} (h : SemidefiniteLift S) :
    Auxiliary S := by
  obtain ⟨N,J,hN,hJ,A₀,A,B,_,_,_,hS⟩ := h
  exact ⟨J ⊕ (N × N),inferInstance,Gram.relation A₀ A B,Gram.polynomial A₀ A B,
    fun x => (hS x).trans (Gram.existence A₀ A B x)⟩

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
