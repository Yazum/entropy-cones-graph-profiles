import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Auxiliary
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-! # Real sign data for a family of univariate polynomials with parameters -/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section

open Polynomial

abbrev Param (I : Type) := Polynomial (MvPolynomial I ℝ)

variable {I : Type}

def spec (x : I → ℝ) (p : Param I) : Polynomial ℝ := p.map (MvPolynomial.eval x)

def Same (a b : ℝ) : Prop := (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

@[refl] theorem Same.refl (a : ℝ) : Same a a := ⟨Iff.rfl,Iff.rfl⟩

theorem Same.symm {a b : ℝ} (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩

theorem Same.trans {a b c : ℝ} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Same.neg {a b : ℝ} (h : Same a b) : (a < 0 ↔ b < 0) := by
  rw [lt_iff_not_ge,lt_iff_not_ge (a := b),le_iff_eq_or_lt,le_iff_eq_or_lt (a := (0:ℝ)) (b := b),
    eq_comm (a := 0),eq_comm (a := 0) (b := b),h.1,h.2]

def Agree (P : Finset (Param I)) (x y : I → ℝ) (s t : ℝ) : Prop :=
  ∀ p ∈ P, Same ((spec x p).eval s) ((spec y p).eval t)

def ClosedUnderD (P : Finset (Param I)) : Prop :=
  ∀ p ∈ P, derivative p ∈ P

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
