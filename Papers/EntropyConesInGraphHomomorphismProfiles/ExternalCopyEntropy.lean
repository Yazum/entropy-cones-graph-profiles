import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalCopyLaw
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyIdentities

/-! # Entropy and conditional independence of actual finite copies -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ Z T : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z] [Fintype T]

omit [Fintype Ξ] in
theorem finitePushforward_eq_of_agree_on_support (w : Ω → ℝ)
    (X Y : Ω → Ξ) (h : ∀ x, w x ≠ 0 → X x = Y x) :
    finitePushforward w X = finitePushforward w Y := by
  funext y
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · simp only [hx, ite_self]
  · rw [h x hx]

omit [Fintype Ξ] in
theorem conditionalCopyWeight_same_condition (w : Ω → ℝ) (Y : Ω → Ξ)
    (q : Ω × Ω) (hq : conditionalCopyWeight w Y q ≠ 0) : Y q.1 = Y q.2 := by
  by_contra h
  exact hq (conditionalCopyWeight_eq_zero_of_ne w Y h)

/-- The copied observation has the same joint law with the conditioning
variable as the original observation. -/
theorem finitePushforward_conditionalCopyWeight_copy_joint {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (R : Ω → Z) :
    finitePushforward (conditionalCopyWeight w Y) (fun q => (R q.2, Y q.1)) =
      finitePushforward w (fun x => (R x, Y x)) := by
  calc
    _ = finitePushforward (conditionalCopyWeight w Y) (fun q => (R q.2, Y q.2)) := by
      apply finitePushforward_eq_of_agree_on_support
      intro q hq
      rw [conditionalCopyWeight_same_condition w Y q hq]
    _ = _ := finitePushforward_conditionalCopyWeight_right hw Y (fun x => (R x, Y x))

omit [Fintype Ξ] in
/-- Any function of the conditioning variable can be retained jointly with
the copied observation. -/
theorem finitePushforward_conditionalCopyWeight_copy_partial {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (R : Ω → Z) (f : Ξ → T) :
    finitePushforward (conditionalCopyWeight w Y) (fun q => (R q.2, f (Y q.1))) =
      finitePushforward w (fun x => (R x, f (Y x))) := by
  calc
    _ = finitePushforward (conditionalCopyWeight w Y) (fun q => (R q.2, f (Y q.2))) := by
      apply finitePushforward_eq_of_agree_on_support
      intro q hq
      rw [conditionalCopyWeight_same_condition w Y q hq]
    _ = _ := finitePushforward_conditionalCopyWeight_right hw Y (fun x => (R x, f (Y x)))

theorem conditionalEntropy_conditionalCopyWeight_left {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) :
    conditionalEntropy (conditionalCopyWeight w Y) (fun q => X q.1) (fun q => Y q.1) =
      conditionalEntropy w X Y := by
  rw [conditionalEntropy_eq_sub (conditionalCopyWeight_nonneg hw Y),
    conditionalEntropy_eq_sub hw,
    finitePushforward_conditionalCopyWeight_left hw Y (fun x => (X x, Y x)),
    finitePushforward_conditionalCopyWeight_left hw Y Y]

theorem conditionalEntropy_conditionalCopyWeight_right {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (R : Ω → Z) :
    conditionalEntropy (conditionalCopyWeight w Y) (fun q => R q.2) (fun q => Y q.1) =
      conditionalEntropy w R Y := by
  rw [conditionalEntropy_eq_sub (conditionalCopyWeight_nonneg hw Y),
    conditionalEntropy_eq_sub hw, finitePushforward_conditionalCopyWeight_copy_joint hw Y,
    finitePushforward_conditionalCopyWeight_left hw Y]

/-- The conditional entropy of an original and a copied observation adds
exactly, since their conditional joint law is the actual product law. -/
theorem conditionalEntropy_conditionalCopyWeight_pair {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) (R : Ω → T) :
    conditionalEntropy (conditionalCopyWeight w Y)
      (fun q => (X q.1, R q.2)) (fun q => Y q.1) =
      conditionalEntropy w X Y + conditionalEntropy w R Y := by
  unfold conditionalEntropy
  rw [finitePushforward_conditionalCopyWeight_left hw Y Y, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : finitePushforward w Y y = 0
  · simp only [hy, zero_mul, zero_add]
  · rw [finitePushforward_conditionalCopyWeight_conditional hw Y X R y,
      finiteEntropy_prod _ _
        (by rw [sum_finitePushforward, conditionalWeight_sum Y y hy])
        (by rw [sum_finitePushforward, conditionalWeight_sum Y y hy]), mul_add]

/-- Vanishing conditional mutual information, expressed only in finite
observation entropies. No positive-atom hypothesis is used. -/
theorem conditionalCopyWeight_entropy_identity {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) (R : Ω → T) :
    finiteEntropy (finitePushforward (conditionalCopyWeight w Y)
        (fun q => (X q.1, Y q.1))) +
      finiteEntropy (finitePushforward (conditionalCopyWeight w Y)
        (fun q => (R q.2, Y q.1))) -
      finiteEntropy (finitePushforward (conditionalCopyWeight w Y) (fun q => Y q.1)) -
      finiteEntropy (finitePushforward (conditionalCopyWeight w Y)
        (fun q => ((X q.1, R q.2), Y q.1))) = 0 := by
  have hX := finiteEntropy_pair_chain (conditionalCopyWeight_nonneg hw Y)
    (fun q => X q.1) (fun q => Y q.1)
  have hR := finiteEntropy_pair_chain (conditionalCopyWeight_nonneg hw Y)
    (fun q => R q.2) (fun q => Y q.1)
  have hXR := finiteEntropy_pair_chain (conditionalCopyWeight_nonneg hw Y)
    (fun q => (X q.1, R q.2)) (fun q => Y q.1)
  rw [conditionalEntropy_conditionalCopyWeight_left hw Y X] at hX
  rw [conditionalEntropy_conditionalCopyWeight_right hw Y R] at hR
  rw [conditionalEntropy_conditionalCopyWeight_pair hw Y X R] at hXR
  linarith

#print axioms finitePushforward_conditionalCopyWeight_copy_joint
#print axioms conditionalCopyWeight_entropy_identity

end
end EntropyConesInGraphHomomorphismProfiles
