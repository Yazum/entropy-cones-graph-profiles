import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalEntropy
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteProducts

/-!
# Actual conditional copies of finite probability laws

The two coordinates are sampled independently conditional on the observed
value. The first coordinate keeps every original observation. Zero atoms and
null conditioning fibers are retained; no full-support premise is needed.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ Z T : Type*} [Fintype Ω] [Fintype Ξ]

/-- A second finite sample drawn from the conditional law of the first. -/
def conditionalCopyWeight (w : Ω → ℝ) (Y : Ω → Ξ) (q : Ω × Ω) : ℝ :=
  w q.1 * conditionalWeight w Y (Y q.1) q.2

omit [Fintype Ξ] in
theorem conditionalCopyWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (q : Ω × Ω) : 0 ≤ conditionalCopyWeight w Y q :=
  mul_nonneg (hw q.1) (conditionalWeight_nonneg hw Y (Y q.1) q.2)

omit [Fintype Ξ] in
theorem conditionalCopyWeight_eq_zero_of_ne (w : Ω → ℝ) (Y : Ω → Ξ)
    {x x' : Ω} (h : Y x ≠ Y x') : conditionalCopyWeight w Y (x, x') = 0 := by
  simp [conditionalCopyWeight, conditionalWeight, Ne.symm h]

omit [Fintype Ξ] in
theorem conditionalCopyWeight_swap (w : Ω → ℝ) (Y : Ω → Ξ) (q : Ω × Ω) :
    conditionalCopyWeight w Y q.swap = conditionalCopyWeight w Y q := by
  rcases q with ⟨x, x'⟩
  by_cases h : Y x = Y x'
  · simp only [conditionalCopyWeight, conditionalWeight, Prod.swap, h, if_true]
    ring
  · rw [conditionalCopyWeight_eq_zero_of_ne w Y h]
    exact conditionalCopyWeight_eq_zero_of_ne w Y (Ne.symm h)

omit [Fintype Ξ] in
theorem conditionalCopyWeight_sum_right {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (x : Ω) : ∑ x', conditionalCopyWeight w Y (x, x') = w x := by
  simp only [conditionalCopyWeight, ← Finset.mul_sum]
  by_cases hy : finitePushforward w Y (Y x) = 0
  · have hx : w x = 0 := le_antisymm ((le_finitePushforward hw Y x).trans_eq hy) (hw x)
    simp [hx]
  · rw [conditionalWeight_sum Y (Y x) hy, mul_one]

omit [Fintype Ξ] in
theorem conditionalCopyWeight_sum_left {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (x' : Ω) : ∑ x, conditionalCopyWeight w Y (x, x') = w x' := by
  calc
    _ = ∑ x, conditionalCopyWeight w Y (x', x) :=
      Finset.sum_congr rfl fun x _ => conditionalCopyWeight_swap w Y (x', x)
    _ = _ := conditionalCopyWeight_sum_right hw Y x'

omit [Fintype Ξ] in
@[simp] theorem sum_conditionalCopyWeight {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) : ∑ q, conditionalCopyWeight w Y q = ∑ x, w x := by
  rw [Fintype.sum_prod_type]
  simp only [conditionalCopyWeight_sum_right hw Y]

omit [Fintype Ξ] in
theorem finitePushforward_conditionalCopyWeight_fst {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) :
    finitePushforward (conditionalCopyWeight w Y) Prod.fst = w := by
  funext x
  simp only [finitePushforward, Fintype.sum_prod_type]
  have hs (a : Ω) : (∑ b, if a = x then conditionalCopyWeight w Y (a, b) else 0) =
      if a = x then w a else 0 := by
    split_ifs with h
    · exact conditionalCopyWeight_sum_right hw Y a
    · exact Finset.sum_const_zero
  simp only [hs]
  exact Fintype.sum_ite_eq' x w

omit [Fintype Ξ] in
theorem finitePushforward_conditionalCopyWeight_snd {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) :
    finitePushforward (conditionalCopyWeight w Y) Prod.snd = w := by
  funext x
  simp only [finitePushforward, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hs (b : Ω) : (∑ a, if b = x then conditionalCopyWeight w Y (a, b) else 0) =
      if b = x then w b else 0 := by
    split_ifs with h
    · exact conditionalCopyWeight_sum_left hw Y b
    · exact Finset.sum_const_zero
  simp only [hs]
  exact Fintype.sum_ite_eq' x w

omit [Fintype Ξ] in
/-- All original observations, including tuples of all coordinates, keep
their joint distribution. -/
theorem finitePushforward_conditionalCopyWeight_left {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) [Fintype Z] :
    finitePushforward (conditionalCopyWeight w Y) (fun q => X q.1) =
      finitePushforward w X := by
  exact (finitePushforward_comp (conditionalCopyWeight w Y) Prod.fst X).symm.trans
    (congrArg (fun v => finitePushforward v X)
      (finitePushforward_conditionalCopyWeight_fst hw Y))

omit [Fintype Ξ] in
theorem finitePushforward_conditionalCopyWeight_right {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) [Fintype Z] :
    finitePushforward (conditionalCopyWeight w Y) (fun q => X q.2) =
      finitePushforward w X := by
  exact (finitePushforward_comp (conditionalCopyWeight w Y) Prod.snd X).symm.trans
    (congrArg (fun v => finitePushforward v X)
      (finitePushforward_conditionalCopyWeight_snd hw Y))

/-- On every conditioning fiber the two full samples have exactly the
product of the original conditional laws. Both sides vanish on null fibers. -/
theorem conditionalWeight_conditionalCopyWeight {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (y : Ξ) :
    conditionalWeight (conditionalCopyWeight w Y) (fun q => Y q.1) y =
      fun q => conditionalWeight w Y y q.1 * conditionalWeight w Y y q.2 := by
  funext q
  unfold conditionalWeight
  rw [finitePushforward_conditionalCopyWeight_left hw Y Y]
  by_cases h : Y q.1 = y
  · simp only [h, if_true, conditionalCopyWeight, conditionalWeight]
    by_cases h' : Y q.2 = y <;> simp only [h', if_true, if_false, mul_zero, zero_div]
    ring
  · simp only [h, if_false, zero_div, zero_mul]

/-- Exact conditional-independent joint marginals for arbitrary observations
on the original sample and its copy. -/
theorem finitePushforward_conditionalCopyWeight_conditional {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (Y : Ω → Ξ) (X : Ω → Z) (R : Ω → T) (y : Ξ) :
    finitePushforward
      (conditionalWeight (conditionalCopyWeight w Y) (fun q => Y q.1) y)
      (fun q => (X q.1, R q.2)) =
      fun z => finitePushforward (conditionalWeight w Y y) X z.1 *
        finitePushforward (conditionalWeight w Y y) R z.2 := by
  rw [conditionalWeight_conditionalCopyWeight hw Y y]
  exact finitePushforward_prod_map _ _ X R

#print axioms finitePushforward_conditionalCopyWeight_fst
#print axioms conditionalWeight_conditionalCopyWeight

end
end EntropyConesInGraphHomomorphismProfiles
