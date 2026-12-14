import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEBasic
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.Div

/-! # Degree reduction at the roots of a specialized polynomial

Truncate the divisor above the prescribed specialized degree. At each step of
pseudo-division multiply by its leading coefficient twice, so the sign at
each root is unchanged even if that coefficient is negative.
-/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE

noncomputable section

open Polynomial

variable {I : Type}

/-- No degree drop under specialization of the divisor. -/
private theorem remainder_full (p q : Param I) (hq : 0 < q.natDegree) :
    ∃ r : Param I, r.natDegree < q.natDegree ∧ ∀ (x : I → ℝ) (t : ℝ),
      (spec x q).natDegree = q.natDegree → (spec x q).eval t = 0 →
      Same ((spec x p).eval t) ((spec x r).eval t) := by
  by_cases hp : p.natDegree < q.natDegree
  · exact ⟨p, hp, fun _ _ _ _ => Same.refl _⟩
  have hle := le_of_not_gt hp
  let u := C q.leadingCoeff * q.cancelLeads p
  have hu : u.natDegree < p.natDegree :=
    (natDegree_C_mul_le _ _).trans_lt
      (natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle (hq.trans_le hle))
  obtain ⟨r, hr, hs⟩ := remainder_full u q hq
  refine ⟨r, hr, fun x t hx ht => Same.trans ?_ (hs x t hx ht)⟩
  have hc : MvPolynomial.eval x q.leadingCoeff ≠ 0 :=
    fun h => (natDegree_map_lt' h hq).ne hx
  have he : (spec x u).eval t =
      (MvPolynomial.eval x q.leadingCoeff) ^ 2 * (spec x p).eval t := by
    unfold spec at ht ⊢
    simp only [u, cancelLeads, Nat.sub_eq_zero_of_le hle, pow_zero, mul_one,
      Polynomial.map_mul, Polynomial.map_sub, map_C, eval_mul, eval_sub, eval_C, ht,
      mul_zero, sub_zero, sq, mul_assoc]
  rw [he]
  have hpos := sq_pos_of_ne_zero hc
  exact ⟨(mul_eq_zero_iff_left hpos.ne').symm, (mul_pos_iff_of_pos_left hpos).symm⟩
termination_by p.natDegree

/-- One polynomial works at all parameter values where the degree of the
specialized divisor is exactly the prescribed positive number `m`. -/
theorem remainder (p q : Param I) (m : ℕ) (hm : 0 < m) :
    ∃ r : Param I, r.natDegree < m ∧ ∀ (x : I → ℝ) (t : ℝ),
      (spec x q).natDegree = m → (spec x q).eval t = 0 →
      Same ((spec x p).eval t) ((spec x r).eval t) := by
  let d := q %ₘ (X ^ (m + 1))
  have hd : d.natDegree ≤ m := by
    have hne : (X ^ (m + 1) : Param I) ≠ 1 := by
      intro h
      have := congrArg natDegree h
      simp only [natDegree_X_pow, natDegree_one, Nat.succ_ne_zero] at this
    have h := natDegree_modByMonic_lt q (monic_X_pow (m + 1)) hne
    rw [natDegree_X_pow] at h
    exact Nat.le_of_lt_succ h
  have hspec (x : I → ℝ) (hx : (spec x q).natDegree = m) : spec x d = spec x q := by
    unfold spec at hx ⊢
    rw [show d = q %ₘ X ^ (m + 1) from rfl, map_modByMonic _ (monic_X_pow _),
      Polynomial.map_pow, map_X, modByMonic_eq_self_iff (monic_X_pow _), degree_X_pow]
    apply lt_of_le_of_lt degree_le_natDegree
    rw [hx]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  by_cases hdeg : d.natDegree = m
  · obtain ⟨r, hr, hs⟩ := remainder_full p d (hdeg.symm ▸ hm)
    refine ⟨r, hr.trans_eq hdeg, fun x t hx ht => hs x t ?_ ?_⟩
    · rw [hspec x hx, hx, hdeg]
    · rwa [hspec x hx]
  refine ⟨0, by simpa using hm, fun x _ hx _ => ?_⟩
  have hle : (spec x d).natDegree ≤ d.natDegree := natDegree_map_le
  rw [hspec x hx, hx] at hle
  exact (hdeg (hd.antisymm hle)).elim

end

#print axioms remainder

end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
