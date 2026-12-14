import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonDefinitions
import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileGraphs

/-! # Exact profile edge counts and the constant-graphon extra ray -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

def profileCopyCount (I : Type) [Fintype I] : ProfileIndex I → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr j) => 1 + (j.1 + 1) * Fintype.card (NonemptySubset I)

omit [Fintype V] in
theorem profileGraph_edgeSet_ncard (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (a : ProfileIndex I) :
    (profileGraph H r a).edgeSet.ncard = profileCopyCount I a * H.edgeSet.ncard := by
  rcases a with u | (A | j)
  · change H.edgeSet.ncard = 1 * H.edgeSet.ncard
    exact (one_mul _).symm
  · change (TemplateGluing.graph H (fun _ : Unit => rootGroupSet r A.1)).edgeSet.ncard = _
    rw [TemplateGluing.edgeSet_ncard H _ (fun _ => rootGroupSet_independent H r hroot A.1)]
    simp [profileCopyCount]
  · change (TemplateGluing.graph H
      (fun q : NonemptySubset I × Fin (j.1 + 1) => rootGroupSet r q.1.1)).edgeSet.ncard = _
    rw [TemplateGluing.edgeSet_ncard H _ (fun q : NonemptySubset I × Fin (j.1 + 1) => rootGroupSet_independent H r hroot q.1.1)]
    simp only [profileCopyCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring

omit [Fintype V] in
theorem profileCopyCount_eq_flat (a : ProfileIndex I) :
    (profileCopyCount I a : ℝ) = flatProfile (1, (0 : NonemptySubset I → ℝ)) a := by
  rcases a with u | (A | j) <;> simp [profileCopyCount, flatProfile]

omit [Fintype I] in
theorem edgeFinset_card_eq_ncard (H : SimpleGraph V) : H.edgeFinset.card = H.edgeSet.ncard := by
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The constant is exp(-1/e(H)); the positive-edge assumption is only needed
when identifying its profile with the unit extra ray. -/
def densityRayGraphon (H : SimpleGraph V) : Graphon :=
  Graphon.const (Real.exp (-(H.edgeSet.ncard : ℝ)⁻¹))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))))

omit [Fintype I] [Fintype V] in
theorem densityRayGraphon_homDensity_pos (H : SimpleGraph V)
    {W : Type} [Fintype W] (F : SimpleGraph W) : 0 < (densityRayGraphon H).homDensity F := by
  rw [densityRayGraphon, Graphon.homDensity_const]
  exact pow_pos (Real.exp_pos _) _

/-- This is the actual integral-defined graphon profile, not a formal scaling vector. -/
theorem densityRayGraphon_profileLog (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (hroot : H.IsIndepSet (Set.range r)) (he : 0 < H.edgeSet.ncard) :
    (fun a => -Real.log ((densityRayGraphon H).homDensity (profileGraph H r a))) =
      flatProfile (1, (0 : NonemptySubset I → ℝ)) := by
  funext a
  rw [densityRayGraphon, Graphon.homDensity_const, Real.log_pow, Real.log_exp,
    edgeFinset_card_eq_ncard, profileGraph_edgeSet_ncard H r hroot]
  have he0 : (H.edgeSet.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [Nat.cast_mul, ← profileCopyCount_eq_flat]
  field_simp

end

#print axioms profileGraph_edgeSet_ncard
#print axioms densityRayGraphon_profileLog

end EntropyConesInGraphHomomorphismProfiles



