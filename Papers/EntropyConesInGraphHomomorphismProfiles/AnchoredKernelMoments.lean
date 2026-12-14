import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredHomFibers
import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredVertexCounts

/-!
# Root moments in a fixed anchor fiber

The probability law is the uniform law on the actual finite template Hom
fiber. Its atoms and root marginals may vanish. Normalization statements
explicitly require a positive total fiber count; the zero case is proved
separately in `AnchoredHomFibers`.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V W B : Type*} {J : B → Type*}

abbrev AnchorExtensionHom (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (center : AnchorHom H A G y) (b : B) (j : J b) :=
  {f : AnchorHom H A G y // ∀ v, v ∈ S b j → f.val v = center.val v}

def anchorCompatibleHoms (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W) (b : B)
    (f : Σ center : AnchorHom H A G y, ∀ j, AnchorExtensionHom H A S G y center b j) :
    TemplateGluing.CompatibleHoms H (fun j => A ∪ S b j) G where
  center := f.1.val
  copies j := (f.2 j).val.val
  agree j v hv := by
    rcases hv with hv | hv
    · exact ((f.2 j).val.property ⟨v, hv⟩).trans (f.1.property ⟨v, hv⟩).symm
    · exact (f.2 j).property v hv

/-- With anchors fixed, choices on attached copies still form an exact product. -/
noncomputable def blockHomExtensionsEquiv (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W) (b : B) :
    BlockAnchorHom H A S G y b ≃
      (Σ center : AnchorHom H A G y, ∀ j, AnchorExtensionHom H A S G y center b j) where
  toFun f := ⟨blockToAnchorHom H A S G y b f, fun j =>
    ⟨⟨f.val.comp (TemplateGluing.copy H (fun j => A ∪ S b j) (some j)).toHom, fun a => by
      change f.val (TemplateGluing.copyVertex _ (some j) a.val) = y a
      rw [TemplateGluing.copyVertex_some_of_mem _ j a.val (Or.inl a.property)]
      exact f.property a⟩, fun v hv => by
        change f.val (TemplateGluing.copyVertex _ (some j) v) = f.val (Sum.inl v)
        rw [TemplateGluing.copyVertex_some_of_mem _ j v (Or.inr hv)]⟩⟩
  invFun f := ⟨(anchorCompatibleHoms H A S G y b f).glue, f.1.property⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    cases x with
    | inl v => rfl
    | inr p =>
      obtain ⟨j, v, hv⟩ := p
      change f.val (TemplateGluing.copyVertex _ (some j) v) =
        f.val (Sum.inr ⟨j, ⟨v, hv⟩⟩)
      rw [TemplateGluing.copyVertex_some_of_notMem _ j v hv]
  right_inv f := by
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    funext j
    apply Subtype.ext
    apply Subtype.ext
    ext v
    exact (anchorCompatibleHoms H A S G y b f).glueFun_copyVertex (some j) v

def anchorRootObservation (H : SimpleGraph V) (A : Set V) (G : SimpleGraph W)
    (y : A → W) (R : Set V) (f : AnchorHom H A G y) : R → W :=
  fun v => f.val v.val

def anchorExtensionFiberEquiv (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (center : AnchorHom H A G y) (b : B) (j : J b) :
    AnchorExtensionHom H A S G y center b j ≃
      {f : AnchorHom H A G y //
        anchorRootObservation H A G y (S b j) f =
          anchorRootObservation H A G y (S b j) center} where
  toFun f := ⟨f.val, funext fun v => f.property v.val v.property⟩
  invFun f := ⟨f.val, fun v hv => congrFun f.property ⟨v, hv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V] [Fintype W]

noncomputable def anchorRootProbability (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) (R : Set V) : (R → W) → ℝ :=
  finitePushforward (uniformFiniteWeight (AnchorHom H A G y)) (anchorRootObservation H A G y R)

theorem anchorExtensionCount_eq_fiber (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (center : AnchorHom H A G y) (b : B) (j : J b) :
    Nat.card (AnchorExtensionHom H A S G y center b j) =
      finiteFiberCount (anchorRootObservation H A G y (S b j))
        (anchorRootObservation H A G y (S b j) center) := by
  unfold finiteFiberCount
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_congr (anchorExtensionFiberEquiv H A S G y center b j)

theorem anchorExtensionCount_eq_mass (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (hM : 0 < Nat.card (AnchorHom H A G y)) (center : AnchorHom H A G y)
    (b : B) (j : J b) :
    (Nat.card (AnchorExtensionHom H A S G y center b j) : ℝ) =
      (Nat.card (AnchorHom H A G y) : ℝ) *
        anchorRootProbability H A G y (S b j)
          (anchorRootObservation H A G y (S b j) center) := by
  rw [anchorRootProbability, finitePushforward_uniform, anchorExtensionCount_eq_fiber,
    Fintype.card_eq_nat_card]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')).symm

theorem anchorRootProbability_sum (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y))
    (R : Set V) :
    ∑ x, anchorRootProbability H A G y R x = 1 := by
  letI : Nonempty (AnchorHom H A G y) := (Nat.card_pos_iff.mp hM).1
  exact (sum_finitePushforward _ _).trans uniformFiniteWeight_sum

theorem anchorRootProbability_nonneg (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) (R : Set V) (x : R → W) :
    0 ≤ anchorRootProbability H A G y R x := by
  rw [anchorRootProbability, finitePushforward_uniform]
  positivity

theorem blockFiberCount_eq_sum_prod [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B) :
    Nat.card (BlockAnchorHom H A S G y b) =
      ∑ center : AnchorHom H A G y, ∏ j, Nat.card (AnchorExtensionHom H A S G y center b j) := by
  rw [Nat.card_congr (blockHomExtensionsEquiv H A S G y b), Nat.card_sigma]
  congr 1
  funext center
  exact Nat.card_pi

theorem blockFiberCount_eq_mass_moment [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) (b : B) :
    (Nat.card (BlockAnchorHom H A S G y b) : ℝ) =
      (Nat.card (AnchorHom H A G y) : ℝ) ^ (Nat.card (J b) + 1) *
        finiteExpectation (uniformFiniteWeight (AnchorHom H A G y))
          (fun f => ∏ j, anchorRootProbability H A G y (S b j)
            (anchorRootObservation H A G y (S b j) f)) := by
  have hM0 : (Nat.card (AnchorHom H A G y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [blockFiberCount_eq_sum_prod, Nat.cast_sum]
  simp_rw [Nat.cast_prod, anchorExtensionCount_eq_mass H A S G y hM,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [← Finset.mul_sum]
  simp only [finiteExpectation, uniformFiniteWeight, ← Finset.mul_sum,
    Fintype.card_eq_nat_card, pow_succ]
  field_simp

/-- The total mass of the source's rooted kernel at a fixed anchor tuple. -/
noncomputable def anchorMass (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) : ℝ :=
  (Nat.card (AnchorHom H A G y) : ℝ) / (Nat.card W : ℝ) ^ Nat.card ↥(Aᶜ)

omit [Fintype V] [Fintype W] in
theorem anchorMass_nonneg (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) : 0 ≤ anchorMass H A G y := by
  unfold anchorMass
  positivity

omit [Fintype V] in
theorem anchorMass_pos [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) (hM : 0 < Nat.card (AnchorHom H A G y)) :
    0 < anchorMass H A G y := by
  exact div_pos (Nat.cast_pos.mpr hM) (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)

/-- A root marginal density relative to the full-support uniform host law. -/
noncomputable def anchorMarginalDensity (H : SimpleGraph V) (A : Set V)
    (G : SimpleGraph W) (y : A → W) (R : Set V) (x : R → W) : ℝ :=
  (Nat.card W : ℝ) ^ Nat.card R * anchorRootProbability H A G y R x

noncomputable def anchorNormalizedMoment [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B) : ℝ :=
  finiteExpectation (uniformFiniteWeight (AnchorHom H A G y))
    (fun f => ∏ j, anchorMarginalDensity H A G y (S b j)
      (anchorRootObservation H A G y (S b j) f))

theorem anchorNormalizedMoment_eq [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B) :
    anchorNormalizedMoment H A S G y b =
      (Nat.card W : ℝ) ^ (∑ j, Nat.card (S b j)) *
        finiteExpectation (uniformFiniteWeight (AnchorHom H A G y))
          (fun f => ∏ j, anchorRootProbability H A G y (S b j)
            (anchorRootObservation H A G y (S b j) f)) := by
  simp only [anchorNormalizedMoment, anchorMarginalDensity, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, finiteExpectation_const_mul]

theorem blockConditionalDensity_eq_mass_pow_moment [Nonempty W] [∀ b, Fintype (J b)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B)
    (hAS : ∀ j, Disjoint A (S b j)) (hM : 0 < Nat.card (AnchorHom H A G y)) :
    blockConditionalDensity H A S G y b =
      anchorMass H A G y ^ (Nat.card (J b) + 1) *
        anchorNormalizedMoment H A S G y b := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hp : ((Nat.card W : ℝ) ^ Nat.card ↥(Aᶜ)) ^ (Nat.card (J b) + 1) =
      (Nat.card W : ℝ) ^ Nat.card (BlockInterior A S b) *
        (Nat.card W : ℝ) ^ (∑ j, Nat.card (S b j)) := by
    rw [← pow_mul, Nat.mul_comm (Nat.card ↥(Aᶜ)),
      ← card_blockInterior_add_roots A S b hAS, pow_add]
  rw [blockConditionalDensity, blockFiberCount_eq_mass_moment H A S G y hM b,
    anchorMass, anchorNormalizedMoment_eq, div_pow, hp]
  field_simp

theorem product_blockConditionalDensity_eq_mass_pow [Nonempty W] [Fintype B]
    [∀ b, Fintype (J b)] (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (hAS : ∀ b j, Disjoint A (S b j))
    (hM : 0 < Nat.card (AnchorHom H A G y)) :
    (∏ b, blockConditionalDensity H A S G y b) =
      anchorMass H A G y ^ (∑ b, (Nat.card (J b) + 1)) *
        ∏ b, anchorNormalizedMoment H A S G y b := by
  simp_rw [blockConditionalDensity_eq_mass_pow_moment H A S G y _ (hAS _) hM,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Equal copy counts give the same positive normalization factor on every
positive anchor fiber; zero fibers vanish on both nonempty block families. -/
theorem homDensity_le_of_anchor_normalizedMoments_le
    {C : Type*} {L : C → Type*} [Nonempty W] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] [∀ b, Fintype (J b)] [∀ c, Fintype (L c)]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (T : ∀ c, L c → Set V) (G : SimpleGraph W)
    (hAS : ∀ b j, Disjoint A (S b j)) (hAT : ∀ c j, Disjoint A (T c j))
    (hcopies : (∑ b, (Nat.card (J b) + 1)) = ∑ c, (Nat.card (L c) + 1))
    (hcmp : ∀ y : A → W, 0 < Nat.card (AnchorHom H A G y) →
      (∏ b, anchorNormalizedMoment H A S G y b) ≤
        ∏ c, anchorNormalizedMoment H A T G y c) :
    homDensity (graph H A S) G ≤ homDensity (graph H A T) G := by
  rw [homDensity_eq_anchor_average_prod, homDensity_eq_anchor_average_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro y _
  by_cases hM : Nat.card (AnchorHom H A G y) = 0
  · rw [product_blockConditionalDensity_eq_zero_of_anchor_zero H A S G y hM,
      product_blockConditionalDensity_eq_zero_of_anchor_zero H A T G y hM]
  · have hpos := Nat.pos_of_ne_zero hM
    rw [product_blockConditionalDensity_eq_mass_pow H A S G y hAS hpos,
      product_blockConditionalDensity_eq_mass_pow H A T G y hAT hpos, hcopies]
    exact mul_le_mul_of_nonneg_left (hcmp y hpos) (pow_nonneg (anchorMass_nonneg H A G y) _)

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

