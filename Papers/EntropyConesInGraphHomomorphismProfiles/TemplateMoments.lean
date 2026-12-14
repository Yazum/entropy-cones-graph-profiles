import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateGluing
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteLaws

/-! # Exact moments of actual glued graph homomorphism counts

Root laws are pushforwards of the uniform law on the actual Hom type.
The rooted extension counts and their product factorization are proved from
the graph gluing equivalence, with no weighted or colored graph assumptions.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TemplateGluing

noncomputable section

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]

def rootObservation (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (f : H →g G) : S → W := fun v => f v.1

def rootProbability (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V) : (S → W) → ℝ :=
  finitePushforward (uniformFiniteWeight (H →g G)) (rootObservation H G S)

def extensionFiberEquiv (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (center : H →g G) (i : I) :
    ExtensionHom H S G center i ≃
      {f : H →g G // rootObservation H G (S i) f = rootObservation H G (S i) center} where
  toFun f := ⟨f.1, funext fun v => f.2 v.1 v.2⟩
  invFun f := ⟨f.1, fun v hv => congrFun f.2 ⟨v, hv⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [Fintype I] in
theorem extension_count_eq_fiber (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (center : H →g G) (i : I) :
    Nat.card (ExtensionHom H S G center i) =
      finiteFiberCount (rootObservation H G (S i)) (rootObservation H G (S i) center) := by
  unfold finiteFiberCount
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_congr (extensionFiberEquiv H S G center i)

omit [Fintype I] in
theorem extension_count_eq_mass (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (hM : 0 < homCount H G) (center : H →g G) (i : I) :
    (Nat.card (ExtensionHom H S G center i) : ℝ) =
      (homCount H G : ℝ) * rootProbability H G (S i) (rootObservation H G (S i) center) := by
  rw [rootProbability, finitePushforward_uniform, extension_count_eq_fiber,
    ← homCount_eq_card]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')).symm

omit [Fintype V] [Fintype W] [Fintype I] in
theorem lift_hom_injective (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    Function.Injective (fun f : H →g G => f.comp (projection H S)) := by
  intro f g h
  ext v
  have hv := congrArg (fun q : graph H S →g G => q (Sum.inl v)) h
  exact hv

theorem homCount_le_gluing (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    homCount H G ≤ homCount (graph H S) G :=
  Nat.card_le_card_of_injective _ (lift_hom_injective H S G)

theorem homCount_gluing_pos_iff (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W) :
    0 < homCount (graph H S) G ↔ 0 < homCount H G := by
  constructor
  · intro h
    obtain ⟨f⟩ := (homCount_pos_iff _ _).mp h
    exact (homCount_pos_iff _ _).mpr ⟨f.comp (copy H S none).toHom⟩
  · intro h
    exact h.trans_le (homCount_le_gluing H S G)

/-- The root marginal is strictly positive on every realized homomorphism. -/
theorem rootProbability_at_pos (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) (f : H →g G) :
    0 < rootProbability H G S (rootObservation H G S f) := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  exact finitePushforward_uniform_at_pos _ f

theorem rootProbability_sum (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) : ∑ y, rootProbability H G S y = 1 := by
  letI : Nonempty (H →g G) := (homCount_pos_iff H G).mp hM
  exact (sum_finitePushforward _ _).trans uniformFiniteWeight_sum

/-- The exact count form of the gluing moment identity, before normalizing
each marginal by its collision probability. -/
theorem homCount_eq_root_moment (H : SimpleGraph V) (S : I → Set V) (G : SimpleGraph W)
    (hM : 0 < homCount H G) :
    (homCount (graph H S) G : ℝ) =
      (homCount H G : ℝ) ^ (Fintype.card I + 1) *
        finiteExpectation (uniformFiniteWeight (H →g G))
          (fun f => ∏ i, rootProbability H G (S i) (rootObservation H G (S i) f)) := by
  have hM0 : (homCount H G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcount : (homCount (graph H S) G : ℝ) =
      ∑ f : H →g G, ∏ i, (Nat.card (ExtensionHom H S G f i) : ℝ) := by
    exact_mod_cast homCount_eq_sum_prod H S G
  rw [hcount]
  simp_rw [extension_count_eq_mass H S G hM, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  rw [← Finset.mul_sum]
  simp only [finiteExpectation, uniformFiniteWeight, ← Finset.mul_sum,
    ← homCount_eq_card, pow_succ]
  field_simp

def doubleGraph (H : SimpleGraph V) (S : Set V) : SimpleGraph (Vertex (fun _ : Unit => S)) :=
  graph H (fun _ : Unit => S)

/-- Equation (rawD), with the collision sum of the actual root law. -/
theorem homCount_doubleGraph (H : SimpleGraph V) (G : SimpleGraph W) (S : Set V)
    (hM : 0 < homCount H G) :
    (homCount (doubleGraph H S) G : ℝ) =
      (homCount H G : ℝ) ^ 2 * ∑ y, (rootProbability H G S y) ^ 2 := by
  have h := homCount_eq_root_moment H (fun _ : Unit => S) G hM
  simp only [Fintype.card_unit, Nat.reduceAdd, Finset.prod_const, Finset.card_univ,
    pow_one] at h
  unfold doubleGraph
  rw [h]
  congr 1
  symm
  simpa only [finiteExpectation, pow_two] using
    finitePushforward_expectation (uniformFiniteWeight (H →g G)) (rootObservation H G S)
      (rootProbability H G S)

end
end TemplateGluing

#print axioms TemplateGluing.homCount_gluing_pos_iff
#print axioms TemplateGluing.homCount_eq_root_moment
#print axioms TemplateGluing.homCount_doubleGraph

end EntropyConesInGraphHomomorphismProfiles

