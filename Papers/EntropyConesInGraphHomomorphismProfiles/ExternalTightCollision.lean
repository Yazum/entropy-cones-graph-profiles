import Papers.EntropyConesInGraphHomomorphismProfiles.CommonEventEntropy
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformConditionalProducts
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteProducts

/-! # Collision bounds for the finite random-binning construction

All laws and averages below are finite real sums. Vanishing atoms are retained.
These estimates are the probabilistic step in the one-coordinate modular
convolution theorem needed for tight/modular decomposition.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := 100000) tightCollisionDecEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {Ω Ξ Z B : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z] [Fintype B]

/-- Collision probability of two independent samples of a finite law. -/
def finiteCollision (w : Ω → ℝ) : ℝ := ∑ x, w x ^ 2

omit [Fintype Ξ] [Fintype Z] [Fintype B] in
theorem finiteCollision_nonneg (w : Ω → ℝ) : 0 ≤ finiteCollision w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype Ξ] [Fintype Z] [Fintype B] in
theorem finiteCollision_pos {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) : 0 < finiteCollision w := by
  have hs : 0 < ∑ x, w x := by rw [hsum]; norm_num
  obtain ⟨x, hx, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hw x)).mp hs
  exact (Finset.sum_pos_iff_of_nonneg (fun x _ => sq_nonneg (w x))).mpr
    ⟨x, hx, sq_pos_of_pos hpos⟩

omit [Fintype Ξ] [Fintype Z] [Fintype B] in
/-- Shannon entropy dominates collision entropy, including laws with zero atoms. -/
theorem neg_log_finiteCollision_le_entropy {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) : -Real.log (finiteCollision w) ≤ finiteEntropy w := by
  have hh := finiteExpectation_log_le hw hsum
    (f := w) (fun x hx => lt_of_le_of_ne (hw x) (Ne.symm hx))
  have hleft : finiteExpectation w (fun x => Real.log (w x)) = -finiteEntropy w := by
    simp only [finiteExpectation, finiteEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib,
      neg_neg]
  have hright : finiteExpectation w w = finiteCollision w := by
    simp only [finiteExpectation, finiteCollision, pow_two]
  rw [hleft, hright] at hh
  linarith

omit [Fintype Z] [Fintype B] in
theorem finiteCollision_pushforward (w : Ω → ℝ) (X : Ω → Ξ) :
    finiteCollision (finitePushforward w X) =
      ∑ x, ∑ y, if X x = X y then w x * w y else 0 := by
  have hh := finitePushforward_expectation w X (finitePushforward w X)
  have hh' : finiteCollision (finitePushforward w X) =
      ∑ x, w x * finitePushforward w X (X x) := by
    simpa only [finiteCollision, pow_two] using hh
  rw [hh']
  apply Finset.sum_congr rfl
  intro x _
  simp only [finitePushforward, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : X x = X y <;> simp [he, eq_comm]

omit [Fintype Z] in
/-- Two distinct input letters receive independent uniform hash values. -/
theorem finitePushforward_uniform_hash_pair [Nonempty B] (a b : Ξ) (hab : a ≠ b) :
    finitePushforward (uniformFiniteWeight (Ξ → B)) (fun f => (f a, f b)) =
      uniformFiniteWeight (B × B) := by
  let e := Equiv.piSplitAt a (fun _ : Ξ => B)
  have hh := finitePushforward_uniform_comp_equiv e.symm (fun f : Ξ → B => (f a, f b))
  have he : (fun f : Ξ → B => (f a, f b)) ∘ e.symm =
      Prod.map id (fun f : {j : Ξ // j ≠ a} → B => f ⟨b, Ne.symm hab⟩) := by
    funext z
    simp [e, Equiv.piSplitAt, Ne.symm hab, Prod.map]
  rw [he, finitePushforward_uniform_prod_map] at hh
  have hcoord := finitePushforward_uniform_pi_coord
    (β := fun _ : {j : Ξ // j ≠ a} => B)
    (α := fun _ : {j : Ξ // j ≠ a} => B)
    (fun _ => id) ⟨b, Ne.symm hab⟩
  funext z
  rw [← hh]
  simp only [id_eq] at hcoord
  dsimp only
  have hc : finitePushforward (uniformFiniteWeight ({j : Ξ // j ≠ a} → B))
      (fun f => f ⟨b, Ne.symm hab⟩) z.2 = uniformFiniteWeight B z.2 := by
    simpa only [finitePushforward_id] using hcoord z.2
  calc
    _ = uniformFiniteWeight B z.1 * uniformFiniteWeight B z.2 := by
      rw [finitePushforward_id]
      exact congrArg (fun t => uniformFiniteWeight B z.1 * t) hc
    _ = _ := (uniformFiniteWeight_prod z.1 z.2).symm

omit [Fintype Ω] [Fintype Z] in
/-- The equality probability of a random hash is exact, not an independence assumption. -/
theorem uniform_hash_collision [Nonempty B] (a b : Ξ) :
    finiteExpectation (uniformFiniteWeight (Ξ → B)) (fun f => if f a = f b then 1 else 0) =
      if a = b then 1 else 1 / (Fintype.card B : ℝ) := by
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    exact finiteExpectation_const _ uniformFiniteWeight_sum 1
  rw [if_neg hab]
  have hh := finitePushforward_expectation (uniformFiniteWeight (Ξ → B))
    (fun f => (f a, f b)) (fun z => if z.1 = z.2 then (1 : ℝ) else 0)
  rw [finitePushforward_uniform_hash_pair a b hab] at hh
  unfold finiteExpectation
  rw [← hh]
  simp only [Fintype.sum_prod_type, uniformFiniteWeight_prod,
    mul_ite, mul_one, mul_zero]
  simp only [Fintype.sum_ite_eq, ← pow_two]
  exact uniformFiniteWeight_sq_sum

/-- Exact average collision identity for hashing one variable while retaining
an arbitrary side observation. -/
theorem average_hash_joint_collision [Nonempty B] (w : Ω → ℝ)
    (X : Ω → Ξ) (Y : Ω → Z) :
    finiteExpectation (uniformFiniteWeight (Ξ → B))
      (fun f => finiteCollision (finitePushforward w (fun x => (Y x, f (X x))))) =
      (1 - 1 / (Fintype.card B : ℝ)) *
          finiteCollision (finitePushforward w (fun x => (Y x, X x))) +
        (1 / (Fintype.card B : ℝ)) * finiteCollision (finitePushforward w Y) := by
  simp_rw [finiteCollision_pushforward]
  unfold finiteExpectation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)
  have hterm (x y : Ω) :
      (∑ f : Ξ → B, uniformFiniteWeight (Ξ → B) f *
        (if (Y x, f (X x)) = (Y y, f (X y)) then w x * w y else 0)) =
      (if Y x = Y y then w x * w y else 0) *
        (if X x = X y then 1 else 1 / (Fintype.card B : ℝ)) := by
    have he (f : Ξ → B) :
        uniformFiniteWeight (Ξ → B) f *
          (if (Y x, f (X x)) = (Y y, f (X y)) then w x * w y else 0) =
        (if Y x = Y y then w x * w y else 0) *
          (uniformFiniteWeight (Ξ → B) f * (if f (X x) = f (X y) then 1 else 0)) := by
      by_cases hy : Y x = Y y <;> by_cases hf : f (X x) = f (X y) <;>
        simp [hy, hf, mul_comm]
    simp_rw [he]
    rw [← Finset.mul_sum]
    change _ * finiteExpectation _ _ = _
    rw [uniform_hash_collision]
  calc
    _ = ∑ x, ∑ y, (if Y x = Y y then w x * w y else 0) *
        (if X x = X y then 1 else 1 / (Fintype.card B : ℝ)) := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : Y x = Y y <;> by_cases hx : X x = X y <;>
        simp [hy, hx] <;> ring

/-- The simpler two-term upper bound used for the entropy approximation. -/
theorem average_hash_joint_collision_le [Nonempty B] (w : Ω → ℝ)
    (X : Ω → Ξ) (Y : Ω → Z) :
    finiteExpectation (uniformFiniteWeight (Ξ → B))
      (fun f => finiteCollision (finitePushforward w (fun x => (Y x, f (X x))))) ≤
      finiteCollision (finitePushforward w (fun x => (Y x, X x))) +
        finiteCollision (finitePushforward w Y) / (Fintype.card B : ℝ) := by
  rw [average_hash_joint_collision]
  have hc := finiteCollision_nonneg (finitePushforward w (fun x => (Y x, X x)))
  have hq : 0 ≤ 1 / (Fintype.card B : ℝ) := by positivity
  simp only [div_eq_mul_inv, one_mul] at *
  nlinarith

#print axioms neg_log_finiteCollision_le_entropy
#print axioms uniform_hash_collision

end
end EntropyConesInGraphHomomorphismProfiles
