import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyDefinitions

/-! # Disjoint ordered root groups

A single embedding records all distinct roots. The shared root set for A is
an actual vertex subset of cardinality k |A|; no disjointness is hidden in a
counting assumption.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V W : Type*} {k : ℕ}

def rootGroupEmbedding (r : (I × Fin k) ↪ V) (A : Finset I) : (A × Fin k) ↪ V where
  toFun q := r (q.1.1, q.2)
  inj' q q' h := by
    have hq := r.injective h
    exact Prod.ext (Subtype.ext (congrArg (fun q : I × Fin k => q.1) hq)) (congrArg (fun q : I × Fin k => q.2) hq)

def rootGroupSet (r : (I × Fin k) ↪ V) (A : Finset I) : Set V :=
  Set.range (rootGroupEmbedding r A)

def rootGroupEquiv (r : (I × Fin k) ↪ V) (A : Finset I) :
    (A × Fin k) ≃ rootGroupSet r A :=
  Equiv.ofInjective (rootGroupEmbedding r A) (rootGroupEmbedding r A).injective

theorem rootGroupSet_subset (r : (I × Fin k) ↪ V) (A : Finset I) :
    rootGroupSet r A ⊆ Set.range r := by
  rintro v ⟨q, rfl⟩
  exact ⟨(q.1.1, q.2), rfl⟩

theorem rootGroupSet_mono (r : (I × Fin k) ↪ V) {A B : Finset I} (hAB : A ⊆ B) :
    rootGroupSet r A ⊆ rootGroupSet r B := by
  rintro v ⟨⟨i, j⟩, rfl⟩
  exact ⟨(⟨i.1, hAB i.2⟩, j), rfl⟩

@[simp] theorem rootGroupSet_empty (r : (I × Fin k) ↪ V) :
    rootGroupSet r ∅ = ∅ := by
  ext v
  simp [rootGroupSet]

@[simp] theorem rootGroupSet_univ [Fintype I] (r : (I × Fin k) ↪ V) :
    rootGroupSet r Finset.univ = Set.range r := by
  apply Set.Subset.antisymm (rootGroupSet_subset r _)
  rintro v ⟨⟨i, j⟩, rfl⟩
  exact ⟨(⟨i, Finset.mem_univ i⟩, j), rfl⟩

theorem card_rootGroupSet [Fintype V] (r : (I × Fin k) ↪ V) (A : Finset I) :
    Fintype.card (rootGroupSet r A) = k * A.card := by
  rw [← Fintype.card_congr (rootGroupEquiv r A)]
  simp [Nat.mul_comm]

theorem rootGroupSet_independent (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (A : Finset I) :
    H.IsIndepSet (rootGroupSet r A) :=
  hroot.mono (rootGroupSet_subset r A)

def rootValuesEquiv (r : (I × Fin k) ↪ V) (A : Finset I) :
    (rootGroupSet r A → W) ≃ (A → Fin k → W) where
  toFun f i j := f (rootGroupEquiv r A (i, j))
  invFun g v := g ((rootGroupEquiv r A).symm v).1 ((rootGroupEquiv r A).symm v).2
  left_inv f := by
    funext v
    change f (rootGroupEquiv r A ((rootGroupEquiv r A).symm v)) = f v
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    funext i j
    simp

/-- Equality of the two concrete ways of reading the roots in A. -/
theorem rootValuesEquiv_observation (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (A : Finset I) (f : H →g G) :
    rootValuesEquiv r A (TemplateGluing.rootObservation H G (rootGroupSet r A) f) =
      restrictObservation (fun g : H →g G => fun i j => g (r (i, j))) A f := by
  rfl

end

#print axioms card_rootGroupSet
#print axioms rootValuesEquiv_observation

end EntropyConesInGraphHomomorphismProfiles

