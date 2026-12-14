import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalLawPowers

/-! # Uniform conditioning on concrete finite product fibers -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ Z : Type*} [Fintype Ω] [Fintype Ξ]

theorem finitePushforward_uniform_equiv (e : Ω ≃ Ξ) (X : Ω → Z) (z : Z) :
    finitePushforward (uniformFiniteWeight Ω) X z =
      finitePushforward (uniformFiniteWeight Ξ) (fun y => X (e.symm y)) z := by
  unfold finitePushforward uniformFiniteWeight
  rw [Fintype.card_congr e]
  simpa only [Equiv.symm_apply_apply] using
    e.sum_comp (fun y => if X (e.symm y) = z then 1 / (Fintype.card Ξ : ℝ) else 0)

omit [Fintype Ξ] in
/-- Conditioning a uniform law is exactly the uniform law on the actual fiber. -/
theorem finitePushforward_conditional_uniform [Nonempty Ω]
    (Y : Ω → Ξ) (y : Ξ) (X : Ω → Z) (z : Z) :
    finitePushforward (conditionalWeight (uniformFiniteWeight Ω) Y y) X z =
      finitePushforward (uniformFiniteWeight {x // Y x = y}) (fun x => X x.1) z := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finitePushforward
  change _ = ∑ x : {x // Y x = y}, if X x.1 = z then 1 / (Fintype.card {x // Y x = y} : ℝ) else 0
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => Y x = y)) (by simp)
    (fun x => if X x = z then 1 / (Fintype.card {x // Y x = y} : ℝ) else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  unfold conditionalWeight
  rw [finitePushforward_uniform]
  by_cases hY : Y x = y <;> by_cases hX : X x = z <;>
    simp [hY, hX, uniformFiniteWeight, finiteFiberCount]
  rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

@[simp] theorem uniformFiniteWeight_prod_pair (x : Ω × Ξ) :
    uniformFiniteWeight (Ω × Ξ) x = uniformFiniteWeight Ω x.1 * uniformFiniteWeight Ξ x.2 := by
  simp [uniformFiniteWeight, Fintype.card_prod, Nat.cast_mul, mul_comm]

theorem finitePushforward_uniform_prod_fst [Nonempty Ξ] (X : Ω → Z) (z : Z) :
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) (fun x => X x.1) z =
      finitePushforward (uniformFiniteWeight Ω) X z := by
  unfold finitePushforward
  simp only [Fintype.sum_prod_type, uniformFiniteWeight_prod_pair]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : X x = z
  · simp only [hx, if_true, ← Finset.mul_sum, uniformFiniteWeight_sum, mul_one]
  · simp [hx]

variable {I : Type*} [Fintype I] {α β : I → Type*}
variable [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]

@[simp] theorem uniformFiniteWeight_pi (x : ∀ i, β i) :
    uniformFiniteWeight (∀ i, β i) x = piWeight (fun i => uniformFiniteWeight (β i)) x := by
  simp [uniformFiniteWeight, piWeight, Fintype.card_pi, Nat.cast_prod]

omit [∀ i, Fintype (α i)] in
theorem finitePushforward_uniform_pi_coord [∀ i, Nonempty (β i)]
    (X : ∀ i, β i → α i) (i : I) (z : α i) :
    finitePushforward (uniformFiniteWeight (∀ i, β i)) (fun x => X i (x i)) z =
      finitePushforward (uniformFiniteWeight (β i)) (X i) z := by
  rw [finitePushforward_uniform_equiv (Equiv.piSplitAt i β)]
  simpa [Equiv.piSplitAt, Equiv.symm] using
    finitePushforward_uniform_prod_fst (Ξ := ∀ j : {j // j ≠ i}, β j.1) (X i) z

/-- Reading every coordinate is the ordinary joint observation. -/
theorem marginalWeight_univ_eq_pushforward (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (z : ∀ i : (Finset.univ : Finset I), α i.1) :
    marginalWeight w X Finset.univ z =
      finitePushforward w X (fun i => z ⟨i, Finset.mem_univ i⟩) := by
  unfold marginalWeight finitePushforward
  apply Finset.sum_congr rfl
  intro x _
  have he : restrictObservation X Finset.univ x = z ↔
      X x = (fun i => z ⟨i, Finset.mem_univ i⟩) := by
    constructor
    · intro h
      funext i
      exact congrFun h ⟨i, Finset.mem_univ i⟩
    · intro h
      funext i
      exact congrFun h i.1
  rw [he]

omit [Fintype Ξ] in
/-- A product description of the actual fiber proves its conditional joint law
is the product of its own one-coordinate marginals. -/
theorem conditional_uniform_product_of_equiv [Nonempty Ω] [∀ i, Nonempty (β i)]
    (Y : Ω → Ξ) (y : Ξ) (X : Ω → ∀ i, α i)
    (e : {x // Y x = y} ≃ ∀ i, β i) (a : ∀ i, β i → α i)
    (he : ∀ z i, X (e.symm z).1 i = a i (z i)) :
    marginalWeight (conditionalWeight (uniformFiniteWeight Ω) Y y) X Finset.univ =
      productReference (fun i => finitePushforward
        (conditionalWeight (uniformFiniteWeight Ω) Y y) (fun x => X x i)) Finset.univ := by
  have hsingle (i : I) (z : α i) :
      finitePushforward (conditionalWeight (uniformFiniteWeight Ω) Y y) (fun x => X x i) z =
        finitePushforward (uniformFiniteWeight (β i)) (a i) z := by
    rw [finitePushforward_conditional_uniform, finitePushforward_uniform_equiv e]
    simpa only [he] using finitePushforward_uniform_pi_coord a i z
  funext z
  rw [marginalWeight_univ_eq_pushforward, finitePushforward_conditional_uniform,
    finitePushforward_uniform_equiv e]
  have hfun : (fun z => X (e.symm z).1) = (fun z i => a i (z i)) := by
    funext z i
    exact he z i
  rw [hfun]
  have hw : uniformFiniteWeight (∀ i, β i) = piWeight (fun i => uniformFiniteWeight (β i)) :=
    funext uniformFiniteWeight_pi
  rw [hw, finitePushforward_piWeight]
  unfold productReference
  simp_rw [hsingle]
  exact (Finset.prod_coe_sort Finset.univ
    (fun i => finitePushforward (uniformFiniteWeight (β i)) (a i) (z ⟨i, Finset.mem_univ i⟩))).symm

#print axioms finitePushforward_conditional_uniform
#print axioms finitePushforward_uniform_pi_coord
#print axioms conditional_uniform_product_of_equiv

end

end EntropyConesInGraphHomomorphismProfiles