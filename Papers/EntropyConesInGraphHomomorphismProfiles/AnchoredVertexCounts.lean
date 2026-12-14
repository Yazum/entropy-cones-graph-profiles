import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredHomFibers

/-! # Exact vertex counts for fixed-anchor normalizations -/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace AnchoredTemplateGluing

variable {V B : Type*} {J : B → Type*}

def blockInteriorEquiv (A : Set V) (S : ∀ b, J b → Set V) (b : B) :
    BlockInterior A S b ≃ (↥(Aᶜ) ⊕ Σ j : J b, ↥((A ∪ S b j)ᶜ)) where
  toFun x := match x with
    | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, hv⟩
    | ⟨Sum.inr p, _⟩ => Sum.inr p
  invFun x := match x with
    | Sum.inl v => ⟨Sum.inl v.val, v.property⟩
    | Sum.inr p => ⟨Sum.inr p, fun h => p.2.property (Or.inl h)⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable def nonanchorSplit (A R : Set V) (hAR : Disjoint A R) :
    ↥(Aᶜ) ≃ R ⊕ ↥((A ∪ R)ᶜ) where
  toFun x := if hx : x.val ∈ R then Sum.inl ⟨x.val, hx⟩
    else Sum.inr ⟨x.val, fun h => h.elim x.property hx⟩
  invFun x := match x with
    | Sum.inl r => ⟨r.val, fun ha => Set.disjoint_left.mp hAR ha r.property⟩
    | Sum.inr z => ⟨z.val, fun ha => z.property (Or.inl ha)⟩
  left_inv x := by
    by_cases hx : x.val ∈ R
    · simp only [dif_pos hx]
    · simp only [dif_neg hx]
  right_inv x := by
    cases x with
    | inl r => simp only [dif_pos r.property]
    | inr z =>
      have hz : z.val ∉ R := fun h => z.property (Or.inr h)
      simp only [dif_neg hz]

variable [Fintype V]

theorem card_nonanchors_split (A R : Set V) (hAR : Disjoint A R) :
    Nat.card ↥(Aᶜ) = Nat.card R + Nat.card ↥((A ∪ R)ᶜ) := by
  rw [Nat.card_congr (nonanchorSplit A R hAR), Nat.card_sum]

theorem card_blockInterior [∀ b, Fintype (J b)] (A : Set V)
    (S : ∀ b, J b → Set V) (b : B) :
    Nat.card (BlockInterior A S b) =
      Nat.card ↥(Aᶜ) + ∑ j, Nat.card ↥((A ∪ S b j)ᶜ) := by
  rw [Nat.card_congr (blockInteriorEquiv A S b), Nat.card_sum, Nat.card_sigma]

theorem card_blockInterior_add_roots [∀ b, Fintype (J b)] (A : Set V)
    (S : ∀ b, J b → Set V) (b : B) (hAS : ∀ j, Disjoint A (S b j)) :
    Nat.card (BlockInterior A S b) + ∑ j, Nat.card (S b j) =
      (Nat.card (J b) + 1) * Nat.card ↥(Aᶜ) := by
  have hs : (∑ j, (Nat.card ↥((A ∪ S b j)ᶜ) + Nat.card (S b j))) =
      ∑ _j : J b, Nat.card ↥(Aᶜ) := by
    apply Finset.sum_congr rfl
    intro j _
    exact (Nat.add_comm _ _).trans (card_nonanchors_split A (S b j) (hAS j)).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card] at hs
  rw [card_blockInterior]
  nlinarith

end AnchoredTemplateGluing
end EntropyConesInGraphHomomorphismProfiles

