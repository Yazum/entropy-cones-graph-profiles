import Papers.EntropyConesInGraphHomomorphismProfiles.GroupedRootLaws

/-! # Actual product fibers for homomorphisms with independent roots -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V W : Type} {k : ℕ}

/-- The observation on all vertices outside the complete root set. -/
def homNonrootVariables (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V)
    (f : H →g G) : {v : V // v ∉ Set.range r} → W := fun v => f v.1

/-- Choices in a single root group compatible with a prescribed nonroot tuple. -/
def AllowedRootGroup (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V)
    (y : {v : V // v ∉ Set.range r} → W) (i : I) :=
  {z : Fin k → W // ∀ j (v : {v : V // v ∉ Set.range r}), H.Adj (r (i, j)) v.1 → G.Adj (z j) (y v)}

instance allowedRootGroup_fintype [Fintype W] (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (y : {v : V // v ∉ Set.range r} → W) (i : I) :
    Fintype (AllowedRootGroup H G r y i) := by
  unfold AllowedRootGroup
  infer_instance
def rootCompletion (r : (I × Fin k) ↪ V) (y : {v : V // v ∉ Set.range r} → W)
    (z : I → Fin k → W) (v : V) : W :=
  if hv : v ∈ Set.range r then z (Classical.choose hv).1 (Classical.choose hv).2 else y ⟨v, hv⟩

@[simp] theorem rootCompletion_root (r : (I × Fin k) ↪ V)
    (y : {v : V // v ∉ Set.range r} → W) (z : I → Fin k → W) (q : I × Fin k) :
    rootCompletion r y z (r q) = z q.1 q.2 := by
  have hq : r q ∈ Set.range r := Set.mem_range_self q
  have he : Classical.choose hq = q := r.injective (Classical.choose_spec hq)
  simp only [rootCompletion, dif_pos hq, he]

@[simp] theorem rootCompletion_nonroot (r : (I × Fin k) ↪ V)
    (y : {v : V // v ∉ Set.range r} → W) (z : I → Fin k → W) (v : {v : V // v ∉ Set.range r}) :
    rootCompletion r y z v.1 = y v := by
  simp only [rootCompletion, dif_neg v.2]

/-- Gluing one legal choice per root group reconstructs an actual homomorphism. -/
def rootCompletionHom (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (f₀ : H →g G)
    (z : ∀ i, AllowedRootGroup H G r (homNonrootVariables H G r f₀) i) : H →g G where
  toFun := rootCompletion r (homNonrootVariables H G r f₀) (fun i => (z i).1)
  map_rel' := by
    intro u v huv
    by_cases hu : u ∈ Set.range r
    · obtain ⟨q, rfl⟩ := hu
      by_cases hv : v ∈ Set.range r
      · exact False.elim (((H.isIndepSet_iff).mp hroot)
          (Set.mem_range_self q) hv huv.ne huv)
      · rw [rootCompletion_root, rootCompletion_nonroot r _ _ ⟨v, hv⟩]
        exact (z q.1).2 q.2 ⟨v, hv⟩ huv
    · by_cases hv : v ∈ Set.range r
      · obtain ⟨q, rfl⟩ := hv
        rw [rootCompletion_root, rootCompletion_nonroot r _ _ ⟨u, hu⟩]
        exact ((z q.1).2 q.2 ⟨u, hu⟩ huv.symm).symm
      · rw [rootCompletion_nonroot r _ _ ⟨u, hu⟩, rootCompletion_nonroot r _ _ ⟨v, hv⟩]
        exact f₀.map_adj huv

/-- The conditional fiber is a concrete product; no conditional independence
is used as an assumption in this equivalence. -/
def homNonrootFiberEquiv (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (f₀ : H →g G) :
    {f : H →g G // homNonrootVariables H G r f = homNonrootVariables H G r f₀} ≃
      ∀ i, AllowedRootGroup H G r (homNonrootVariables H G r f₀) i where
  toFun f i := ⟨fun j => f.1 (r (i, j)), by
    intro j v hv
    have he := congrFun f.2 v
    change f.1 v.1 = f₀ v.1 at he
    simpa only [homNonrootVariables, ← he] using f.1.map_adj hv⟩
  invFun z := ⟨rootCompletionHom H G r hroot f₀ z, by
    funext v
    exact rootCompletion_nonroot r (homNonrootVariables H G r f₀) (fun i => (z i).1) v⟩
  left_inv f := by
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ Set.range r
    · obtain ⟨q, rfl⟩ := hv
      exact rootCompletion_root r (homNonrootVariables H G r f₀) (fun i j => f.1 (r (i, j))) q
    · change rootCompletion r (homNonrootVariables H G r f₀) (fun i j => f.1 (r (i, j))) v = f.1 v
      rw [rootCompletion_nonroot r _ _ ⟨v, hv⟩]
      exact (congrFun f.2 ⟨v, hv⟩).symm
  right_inv z := by
    funext i
    apply Subtype.ext
    funext j
    exact rootCompletion_root r (homNonrootVariables H G r f₀) (fun i => (z i).1) (i, j)

@[simp] theorem homNonrootFiberEquiv_observation (H : SimpleGraph V) (G : SimpleGraph W)
    (r : (I × Fin k) ↪ V) (hroot : H.IsIndepSet (Set.range r)) (f₀ : H →g G)
    (f : {f : H →g G // homNonrootVariables H G r f = homNonrootVariables H G r f₀}) (i : I) :
    (homNonrootFiberEquiv H G r hroot f₀ f i).1 = homRootVariables H G r f.1 i := rfl

/-- Full root and nonroot observations retain the complete homomorphism. -/
theorem homRoot_nonroot_joint_injective [Fintype I]
    (H : SimpleGraph V) (G : SimpleGraph W) (r : (I × Fin k) ↪ V) :
    Function.Injective (fun f : H →g G =>
      (restrictObservation (homRootVariables H G r) Finset.univ f, homNonrootVariables H G r f)) := by
  intro f g hfg
  ext v
  by_cases hv : v ∈ Set.range r
  · obtain ⟨⟨i, j⟩, rfl⟩ := hv
    exact congrFun (congrFun (congrArg Prod.fst hfg) ⟨i, Finset.mem_univ i⟩) j
  · exact congrFun (congrArg Prod.snd hfg) ⟨v, hv⟩

#print axioms homNonrootFiberEquiv
#print axioms homRoot_nonroot_joint_injective

end

end EntropyConesInGraphHomomorphismProfiles
