import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteLaws
import Mathlib.Logic.Equiv.Prod

/-! # Product and restriction laws for finite uniform sampling -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ Y Z : Type*} [Fintype Ω] [Fintype Ξ]

@[simp] theorem uniformFiniteWeight_prod (x : Ω) (y : Ξ) :
    uniformFiniteWeight (Ω × Ξ) (x, y) = uniformFiniteWeight Ω x * uniformFiniteWeight Ξ y := by
  simp only [uniformFiniteWeight, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv]

theorem finitePushforward_uniform_comp_equiv (e : Ω ≃ Ξ) (f : Ξ → Y) :
    finitePushforward (uniformFiniteWeight Ω) (f ∘ e) =
      finitePushforward (uniformFiniteWeight Ξ) f := by
  funext y
  simp only [finitePushforward, uniformFiniteWeight, Fintype.card_congr e, Function.comp_apply]
  exact e.sum_comp (fun x => if f x = y then 1 / (Fintype.card Ξ : ℝ) else 0)

theorem finitePushforward_prod_map (w : Ω → ℝ) (v : Ξ → ℝ) (f : Ω → Y) (g : Ξ → Z) :
    finitePushforward (fun x : Ω × Ξ => w x.1 * v x.2) (Prod.map f g) =
      fun z => finitePushforward w f z.1 * finitePushforward v g z.2 := by
  funext z
  rcases z with ⟨a, b⟩
  simp only [finitePushforward, Fintype.sum_prod_type, Prod.map_apply, Prod.mk.injEq]
  have hh (x : Ω) (y : Ξ) :
      (if f x = a ∧ g y = b then w x * v y else 0) =
        (if f x = a then w x else 0) * (if g y = b then v y else 0) := by
    split_ifs <;> simp_all
  simp_rw [hh, ← Finset.mul_sum, ← Finset.sum_mul]

theorem finitePushforward_uniform_prod_map (f : Ω → Y) (g : Ξ → Z) :
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) (Prod.map f g) =
      fun z => finitePushforward (uniformFiniteWeight Ω) f z.1 *
        finitePushforward (uniformFiniteWeight Ξ) g z.2 := by
  have he : uniformFiniteWeight (Ω × Ξ) =
      fun z => uniformFiniteWeight Ω z.1 * uniformFiniteWeight Ξ z.2 := by
    funext z
    exact uniformFiniteWeight_prod z.1 z.2
  rw [he]
  exact finitePushforward_prod_map _ _ _ _

theorem finitePushforward_uniform_fst [Nonempty Ξ] :
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) Prod.fst = uniformFiniteWeight Ω := by
  funext x
  simp only [finitePushforward, Fintype.sum_prod_type, uniformFiniteWeight_prod]
  have hh (a : Ω) : (∑ b : Ξ, if a = x then uniformFiniteWeight Ω a *
      uniformFiniteWeight Ξ b else 0) = if a = x then uniformFiniteWeight Ω a else 0 := by
    by_cases ha : a = x
    · simp only [ha, if_true, ← Finset.mul_sum, uniformFiniteWeight_sum, mul_one]
    · simp only [ha, if_false, Finset.sum_const_zero]
  simp_rw [hh]
  exact Fintype.sum_ite_eq' x _

theorem finitePushforward_uniform_snd [Nonempty Ω] :
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) Prod.snd = uniformFiniteWeight Ξ := by
  have hh := finitePushforward_uniform_comp_equiv (Equiv.prodComm Ξ Ω)
    (Prod.snd : Ω × Ξ → Ξ)
  change finitePushforward (uniformFiniteWeight (Ξ × Ω)) Prod.fst =
    finitePushforward (uniformFiniteWeight (Ω × Ξ)) Prod.snd at hh
  rw [finitePushforward_uniform_fst] at hh
  exact hh.symm
theorem finitePushforward_uniform_restrict {I : Type*} [Fintype I] {β : I → Type*}
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (p : I → Prop) [DecidablePred p] :
    finitePushforward (uniformFiniteWeight (∀ i, β i)) (fun f (i : {i // p i}) => f i.1) =
      uniformFiniteWeight (∀ i : {i // p i}, β i.1) := by
  let e := Equiv.piEquivPiSubtypeProd p β
  have hh := finitePushforward_uniform_comp_equiv e.symm
    (fun f (i : {i // p i}) => f i.1)
  have he : (fun f (i : {i // p i}) => f i.1) ∘ e.symm = Prod.fst := by
    funext f i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  rw [he, finitePushforward_uniform_fst] at hh
  exact hh.symm

theorem finitePushforward_injective_at (w : Ω → ℝ) {f : Ω → Y}
    (hf : Function.Injective f) (x : Ω) : finitePushforward w f (f x) = w x := by
  simp only [finitePushforward, hf.eq_iff]
  exact Fintype.sum_ite_eq' x w

theorem finitePushforward_sq_sum_injective [Fintype Y] (w : Ω → ℝ) {f : Ω → Y}
    (hf : Function.Injective f) : ∑ y, (finitePushforward w f y) ^ 2 = ∑ x, (w x) ^ 2 := by
  have hh := finitePushforward_expectation w f (finitePushforward w f)
  simpa only [finitePushforward_injective_at w hf, pow_two] using hh

theorem uniformFiniteWeight_sq_sum [Nonempty Ω] :
    ∑ x : Ω, (uniformFiniteWeight Ω x) ^ 2 = 1 / (Fintype.card Ω : ℝ) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformFiniteWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

#print axioms finitePushforward_uniform_restrict

end
end EntropyConesInGraphHomomorphismProfiles


