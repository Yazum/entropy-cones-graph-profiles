import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTableChoices

/-! # Original-template anchor sets and their canonical table labels

This is an explicit relabeling of the original template and anchor set.
No vertex, root, or anchor is discarded.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I V : Type}

def originalOtherAnchors (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) (A : Set V) :
    Set (OtherVertex a z hz) := {v | v.val ∈ A}

theorem originalAnchor_preimage (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A) :
    (templateLabels a z hz) ⁻¹' A =
      otherAnchorSet (I := I) (originalOtherAnchors a z hz A) := by
  ext x
  rcases x with (_ | i) | j
  · simp only [Set.mem_preimage, templateLabels_row, hzA, otherAnchorSet,
      Set.mem_range, otherAnchorEmbedding, Function.Embedding.coeFn_mk]
    simp
  · have hi : a i ∉ A := fun h => Set.disjoint_left.mp haA ⟨i, rfl⟩ h
    simp [hi, otherAnchorSet, otherAnchorEmbedding]
  · constructor
    · intro h
      exact ⟨⟨j, h⟩, rfl⟩
    · rintro ⟨q, hq⟩
      have he : q.val = j := Sum.inr.inj hq
      simpa only [Set.mem_preimage, templateLabels_other, originalOtherAnchors, Set.mem_setOf_eq,
        he] using q.property

def originalAnchorEquiv (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A) :
    otherAnchorSet (I := I) (originalOtherAnchors a z hz A) ≃ A where
  toFun v := ⟨templateLabels a z hz v.val, by
    exact (Set.ext_iff.mp (originalAnchor_preimage a z hz A hzA haA) v.val).mpr v.property⟩
  invFun v := ⟨(templateLabels a z hz).symm v.val, by
    rw [← originalAnchor_preimage a z hz A hzA haA]
    simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using v.property⟩
  left_inv v := Subtype.ext ((templateLabels a z hz).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((templateLabels a z hz).apply_symm_apply v.val)

theorem originalAnchorEquiv_apply (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A)
    (v : otherAnchorSet (I := I) (originalOtherAnchors a z hz A)) :
    (originalAnchorEquiv a z hz A hzA haA v).val = templateLabels a z hz v.val := rfl

theorem originalOtherAnchors_card (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (A : Set V) (hzA : z ∉ A) (haA : Disjoint (Set.range a) A) :
    Nat.card (originalOtherAnchors a z hz A) = Nat.card A :=
  Nat.card_congr ((otherAnchorEquiv (I := I) (originalOtherAnchors a z hz A)).trans
    (originalAnchorEquiv a z hz A hzA haA))

#print axioms originalAnchor_preimage
#print axioms originalAnchorEquiv

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


