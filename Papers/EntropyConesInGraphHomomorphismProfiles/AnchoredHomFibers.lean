import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTemplateGluing
import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateMoments

/-!
# Actual homomorphism fibers at common anchors

Fixing the common anchor images makes the separate blocks independent finite
choices. The equivalence is valid also for no blocks, empty anchor sets, and
zero extension counts. Density normalization uses the actual vertex type.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V W B : Type*} {J : B → Type*}

/-- Homomorphisms of the original template with prescribed anchor values. -/
abbrev AnchorHom (H : SimpleGraph V) (A : Set V) (G : SimpleGraph W) (y : A → W) :=
  {f : H →g G // ∀ a : A, f a.val = y a}

/-- Homomorphisms of a whole local block with the same prescribed anchor values. -/
abbrev BlockAnchorHom (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (b : B) :=
  {f : TemplateGluing.graph H (fun j => A ∪ S b j) →g G //
    ∀ a : A, f (Sum.inl a.val) = y a}

noncomputable def blockHom (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) : TemplateGluing.graph H (fun j => A ∪ S b j) →g graph H A S where
  toFun := blockMap A S b
  map_rel' := by
    intro x y h
    obtain ⟨j, u, v, huv, rfl, rfl⟩ :=
      (TemplateGluing.graph_adj H (fun j => A ∪ S b j) x y).mp h
    exact (graph_adj H A S _ _).mpr ⟨b, j, u, v, huv, rfl, rfl⟩

@[simp] theorem blockMap_anchor (A : Set V) (S : ∀ b, J b → Set V)
    (b : B) (a : A) : blockMap A S b (Sum.inl a.val) = Sum.inl a := by
  simp only [blockMap, TemplateGluing.label, dif_pos a.property]

def anchorAssembleFun (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (f : ∀ b, BlockAnchorHom H A S G y b) :
    Vertex A S → W
  | Sum.inl a => y a
  | Sum.inr ⟨b, x⟩ => (f b).val x.val

theorem anchorAssembleFun_blockMap (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V)
    (G : SimpleGraph W) (y : A → W) (f : ∀ b, BlockAnchorHom H A S G y b)
    (b : B) (x : BlockVertex A S b) :
    anchorAssembleFun H A S G y f (blockMap A S b x) = (f b).val x := by
  by_cases hx : TemplateGluing.label (fun j => A ∪ S b j) x ∈ A
  · simp only [blockMap, dif_pos hx, anchorAssembleFun]
    have h := (f b).property ⟨TemplateGluing.label _ x, hx⟩
    rw [block_anchor_unique A S b x hx] at h
    exact h.symm
  · simp only [blockMap, dif_neg hx, anchorAssembleFun]

noncomputable def assembleAnchorHom (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (f : ∀ b, BlockAnchorHom H A S G y b) : graph H A S →g G where
  toFun := anchorAssembleFun H A S G y f
  map_rel' := by
    intro x y h
    obtain ⟨b, j, u, v, huv, rfl, rfl⟩ := (graph_adj H A S x y).mp h
    change G.Adj
      (anchorAssembleFun H A S G _ f (blockMap A S b (TemplateGluing.copyVertex _ j u)))
      (anchorAssembleFun H A S G _ f (blockMap A S b (TemplateGluing.copyVertex _ j v)))
    rw [anchorAssembleFun_blockMap, anchorAssembleFun_blockMap]
    exact (f b).val.map_adj ((TemplateGluing.copy H _ j).toHom.map_adj huv)

noncomputable def restrictAnchorHom (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (f : graph H A S →g G) :
    Σ y : A → W, ∀ b, BlockAnchorHom H A S G y b :=
  ⟨fun a => f (Sum.inl a), fun b => ⟨f.comp (blockHom H A S b), fun a => by
    change f (blockMap A S b (Sum.inl a.val)) = f (Sum.inl a)
    rw [blockMap_anchor]⟩⟩

/-- Restriction to blocks and pasting with common anchors are inverse operations. -/
noncomputable def homEquivAnchorFibers (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) :
    (graph H A S →g G) ≃ (Σ y : A → W, ∀ b, BlockAnchorHom H A S G y b) where
  toFun := restrictAnchorHom H A S G
  invFun f := assembleAnchorHom H A S G f.1 f.2
  left_inv f := by
    ext x
    cases x with
    | inl a => rfl
    | inr p =>
      obtain ⟨b, x, hx⟩ := p
      change f (blockMap A S b x) = f (Sum.inr ⟨b, ⟨x, hx⟩⟩)
      simp only [blockMap, dif_neg hx]
  right_inv f := by
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    funext b
    apply Subtype.ext
    ext x
    exact anchorAssembleFun_blockMap H A S G f.1 f.2 b x

variable [Fintype V] [Fintype W] [Fintype B] [∀ b, Fintype (J b)]

theorem homCount_eq_sum_anchor_prod (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) :
    homCount (graph H A S) G =
      ∑ y : A → W, ∏ b, Nat.card (BlockAnchorHom H A S G y b) := by
  rw [homCount, Nat.card_congr (homEquivAnchorFibers H A S G), Nat.card_sigma]
  congr 1
  funext y
  exact Nat.card_pi

/-- The vertices of a block which are not among the common anchors. -/
abbrev BlockInterior (A : Set V) (S : ∀ b, J b → Set V) (b : B) :=
  {x : BlockVertex A S b // TemplateGluing.label (fun j => A ∪ S b j) x ∉ A}

theorem card_vertex_eq_anchors_add_blocks (A : Set V) (S : ∀ b, J b → Set V) :
    Nat.card (Vertex A S) = Nat.card A + ∑ b, Nat.card (BlockInterior A S b) := by
  rw [Nat.card_sum, Nat.card_sigma]

noncomputable def blockConditionalDensity (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W) (b : B) : ℝ :=
  (Nat.card (BlockAnchorHom H A S G y b) : ℝ) /
    (Nat.card W : ℝ) ^ Nat.card (BlockInterior A S b)

omit [Fintype V] [Fintype W] [Fintype B] [∀ b, Fintype (J b)] in
theorem blockConditionalDensity_nonneg (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W) (b : B) :
    0 ≤ blockConditionalDensity H A S G y b := by
  unfold blockConditionalDensity
  positivity

theorem homDensity_eq_anchor_average_prod [Nonempty W] (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) :
    homDensity (graph H A S) G =
      (1 / (Nat.card W : ℝ) ^ Nat.card A) *
        ∑ y : A → W, ∏ b, blockConditionalDensity H A S G y b := by
  have hn : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [homDensity, homCount_eq_sum_anchor_prod, card_vertex_eq_anchors_add_blocks, pow_add]
  simp only [Nat.cast_sum, Nat.cast_prod, blockConditionalDensity, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finset.sum_div]
  field_simp

/-- Restricting to the central template preserves the fixed anchor values. -/
noncomputable def blockToAnchorHom (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W) (b : B)
    (f : BlockAnchorHom H A S G y b) : AnchorHom H A G y :=
  ⟨f.val.comp (TemplateGluing.copy H (fun j => A ∪ S b j) none).toHom, f.property⟩

omit [Fintype B] [∀ b, Fintype (J b)] in
theorem blockFiberCount_eq_zero_of_anchor_zero (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (hy : Nat.card (AnchorHom H A G y) = 0) (b : B) :
    Nat.card (BlockAnchorHom H A S G y b) = 0 := by
  have hempty : IsEmpty (AnchorHom H A G y) := Fintype.card_eq_zero_iff.mp
    (by simpa only [Fintype.card_eq_nat_card] using hy)
  letI : IsEmpty (BlockAnchorHom H A S G y b) :=
    ⟨fun f => hempty.false (blockToAnchorHom H A S G y b f)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

omit [Fintype B] [∀ b, Fintype (J b)] in
theorem blockConditionalDensity_eq_zero_of_anchor_zero (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (G : SimpleGraph W) (y : A → W)
    (hy : Nat.card (AnchorHom H A G y) = 0) (b : B) :
    blockConditionalDensity H A S G y b = 0 := by
  rw [blockConditionalDensity, blockFiberCount_eq_zero_of_anchor_zero H A S G y hy b,
    Nat.cast_zero, zero_div]

omit [∀ b, Fintype (J b)] in
theorem product_blockConditionalDensity_eq_zero_of_anchor_zero [Nonempty B]
    (H : SimpleGraph V) (A : Set V) (S : ∀ b, J b → Set V) (G : SimpleGraph W)
    (y : A → W) (hy : Nat.card (AnchorHom H A G y) = 0) :
    (∏ b, blockConditionalDensity H A S G y b) = 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (blockConditionalDensity_eq_zero_of_anchor_zero H A S G y hy b)

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

