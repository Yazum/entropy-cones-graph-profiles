import Papers.EntropyConesInGraphHomomorphismProfiles.TableTemplateLabels
import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostLogCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.RootGroups

/-! # The ordinary table hosts with the manuscript's disjoint root groups -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J V : Type} {k : ℕ}

/-- The first root in each ordered group, as an actual embedding. -/
def activeGroupEmbedding (r : (I × Fin k) ↪ V) (hk : 0 < k) : I ↪ V where
  toFun i := r (i, ⟨0, hk⟩)
  inj' := by
    intro i j h
    exact congrArg Prod.fst (r.injective h)

theorem row_not_active (r : (I × Fin k) ↪ V) (hk : 0 < k) (z : V)
    (hz : z ∉ Set.range r) : z ∉ Set.range (activeGroupEmbedding r hk) := by
  rintro ⟨i, hi⟩
  exact hz ⟨(i, ⟨0, hk⟩), hi⟩

/-- All roots are transported along the same template relabeling. -/
def canonicalGroupEmbedding (r : (I × Fin k) ↪ V) (hk : 0 < k) (z : V)
    (hz : z ∉ Set.range r) :
    (I × Fin k) ↪ Label I (OtherVertex (activeGroupEmbedding r hk) z (row_not_active r hk z hz)) :=
  r.trans (templateLabels (activeGroupEmbedding r hk) z (row_not_active r hk z hz)).symm.toEmbedding

@[simp] theorem canonicalGroupEmbedding_active (r : (I × Fin k) ↪ V) (hk : 0 < k)
    (z : V) (hz : z ∉ Set.range r) (i : I) :
    canonicalGroupEmbedding r hk z hz (i, ⟨0, hk⟩) = Sum.inl (some i) := by
  apply (templateLabels (activeGroupEmbedding r hk) z (row_not_active r hk z hz)).injective
  change _ = _
  simp only [canonicalGroupEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.apply_symm_apply, templateLabels_active]
  rfl

theorem canonicalGroupEmbedding_not_row (r : (I × Fin k) ↪ V) (hk : 0 < k)
    (z : V) (hz : z ∉ Set.range r) :
    Sum.inl none ∉ Set.range (canonicalGroupEmbedding r hk z hz) := by
  rintro ⟨q, hq⟩
  apply hz
  refine ⟨q, ?_⟩
  have hh := congrArg (templateLabels (activeGroupEmbedding r hk) z (row_not_active r hk z hz)) hq
  simpa [canonicalGroupEmbedding] using hh

variable [Fintype J]

/-- The passive root types selected by a group index set A. -/
def passiveSelected (r : (I × Fin k) ↪ Label I J) (A : Finset I) : Finset J :=
  Finset.univ.filter (fun j => Sum.inr j ∈ rootGroupSet r A)

theorem rootGroupSet_eq_selected (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) (A : Finset I) :
    rootGroupSet r A = selectedRootSet A (passiveSelected r A) := by
  ext v
  constructor
  · intro hv
    rcases v with (_ | i) | j
    · exact (hz (rootGroupSet_subset r A hv)).elim
    · obtain ⟨⟨i', t⟩, ht⟩ := hv
      have he : r (i'.1, t) = r (i, ⟨0, hk⟩) := ht.trans (ha i).symm
      have hi : i'.1 = i := congrArg Prod.fst (r.injective he)
      have hAi : i ∈ A := hi ▸ i'.2
      exact ⟨Sum.inl ⟨i, hAi⟩, rfl⟩
    · exact ⟨Sum.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩⟩, rfl⟩
  · rintro ⟨i | j, rfl⟩
    · exact ⟨(i, ⟨0, hk⟩), ha i.1⟩
    · exact (Finset.mem_filter.mp j.2).2

theorem rootGroupSet_card_split [Fintype I] (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) (A : Finset I) :
    A.card + (passiveSelected r A).card = k * A.card := by
  rw [← selectedRootSet_card, ← rootGroupSet_eq_selected r hk ha hz,
    Nat.card_eq_fintype_card, card_rootGroupSet]

/-- Actual grouped root moments are flat in every table host. -/
theorem grouped_rootCommonMoment_eq_one [Fintype I]
    (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)
    [Nonempty (Fin c₀)] [∀ i, Nonempty (Fin (c i))] [∀ j, Nonempty (Fin (d j))]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (r : (I × Fin k) ↪ Label I J) (hk : 0 < k)
    (ha : ∀ i, r (i, ⟨0, hk⟩) = Sum.inl (some i))
    (hz : Sum.inl none ∉ Set.range r) {K : Type} [Fintype K]
    (A : K → Finset I) (j : ℕ) :
    TemplateGluing.rootCommonMoment H (graph T c₀ c d H) (fun i => rootGroupSet r (A i)) j = 1 := by
  simp_rw [rootGroupSet_eq_selected r hk ha hz]
  exact rootCommonMoment_eq_one T c₀ c d H hH hstar A (fun i => passiveSelected r (A i)) j

#print axioms rootGroupSet_eq_selected
#print axioms canonicalGroupEmbedding_active
#print axioms grouped_rootCommonMoment_eq_one

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles


