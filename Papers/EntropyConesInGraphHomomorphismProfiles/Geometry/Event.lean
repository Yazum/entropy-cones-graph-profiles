import Papers.EntropyConesInGraphHomomorphismProfiles.VerifiedMain

/-! # Lemmas on the common event and density slack in the December notation -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
noncomputable section

/-- Lemma 3.1. The sample space is the joint alphabet itself. Thus E
is a single event determined by the observed tuple. No atom or marginal
value is required to carry positive mass. -/
theorem common_event {I : Type} [Fintype I] (hI : 0 < Fintype.card I) {α : I → Type} [∀ i, Fintype (α i)]
    {w : (∀ i, α i) → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    let X := marginalObservations (α := α) id
    let ref : ∀ A : NonemptySubset I, (∀ j : A.1, α j.1) → ℝ := fun _ _ => 1
    let Z := observationFactor w X ref
    let a := fun A => -Real.log (observationSecondMoment w X ref A)
    let m := (Fintype.card (NonemptySubset I) : ℝ)
    ∃ E : Finset (∀ i, α i), Real.exp (-momentGap w Z) / 8 ≤ finiteMass w E ∧
      0 < finiteMass w E ∧ ∀ A : NonemptySubset I,
        a A - momentPenaltyV w Z - 2 * Real.log 8 ≤ entropyVector (conditionedWeight w E) id A.1 ∧
        entropyVector (conditionedWeight w E) id A.1 ≤
          a A + momentPenaltyU w Z + (Real.log 2 + (m - 1) * Real.log (8 * m)) :=
  common_conditioned_entropy_bounds hw hs (marginalObservations (α := α) id)
    (nonemptySubset_card_pos hI)

/-- Lemma 5.2. This inequality holds on the whole density cone. -/
theorem slack {p k : ℕ} (hp : 0 < p) {V : Type} [Fintype V]
    (H : SimpleGraph V) (r : (Fin p × Fin k) ↪ V) (h : H.IsIndepSet (Set.range r))
    {y : ProfileIndex (Fin p) → ℝ} (hy : y ∈ densityLogCone (profileGraph H r)) :
    0 ≤ profileEll y + (p : ℝ) * densityProfileU y + (3 * (p : ℝ) / 2) * densityProfileV y := by
  simpa only [densityEllPenalty_apply,Fintype.card_fin] using
    densityLogCone_ellPenalty_nonneg H r (by simpa using hp) h hy

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
