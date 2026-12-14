import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonComparisons

/-! # The two-graph comparison used in the information-inequality reduction -/

open scoped Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace Graphon

noncomputable section

variable {U V : Type} [Fintype U] [Fintype V]

theorem homDensity_le_of_finite (F : SimpleGraph U) (G : SimpleGraph V)
    (h : ∀ (T : Type) [Fintype T] [Nonempty T] (H : SimpleGraph T),
      EntropyConesInGraphHomomorphismProfiles.homDensity F H ≤
        EntropyConesInGraphHomomorphismProfiles.homDensity G H)
    (W : Graphon) : W.homDensity F ≤ W.homDensity G := by
  let A : Bool → Type := fun b => match b with | false => U | true => V
  letI (b : Bool) : Fintype (A b) := by cases b <;> dsimp only [A] <;> infer_instance
  let B : ∀ b, SimpleGraph (A b) := fun b => by cases b; exact F; exact G
  obtain ⟨n, H, hH⟩ := W.exists_finite_approx_sequence B
  exact le_of_tendsto_of_tendsto' (hH false) (hH true)
    (fun j => h (Fin (n j + 1)) (H j))

theorem homDensity_le_iff_finite_nonempty (F : SimpleGraph U) (G : SimpleGraph V) :
    (∀ W : Graphon, W.homDensity F ≤ W.homDensity G) ↔
      (∀ (T : Type) [Fintype T] [Nonempty T] (H : SimpleGraph T),
        EntropyConesInGraphHomomorphismProfiles.homDensity F H ≤
          EntropyConesInGraphHomomorphismProfiles.homDensity G H) := by
  constructor
  · intro h T _ _ H
    obtain ⟨W, hW⟩ := exists_represents_finite H
    simpa only [hW] using h W
  · exact homDensity_le_of_finite F G

/-- For the nonempty source graphs in the transfer theorem, the empty host adds
only the inequality `0 ≤ 0`, so the quantifier covers every finite simple host. -/
theorem homDensity_le_iff_finite [Nonempty U] [Nonempty V]
    (F : SimpleGraph U) (G : SimpleGraph V) :
    (∀ W : Graphon, W.homDensity F ≤ W.homDensity G) ↔
      (∀ (T : Type) [Fintype T] (H : SimpleGraph T),
        EntropyConesInGraphHomomorphismProfiles.homDensity F H ≤
          EntropyConesInGraphHomomorphismProfiles.homDensity G H) := by
  rw [homDensity_le_iff_finite_nonempty]
  constructor
  · intro h T _ H
    cases isEmpty_or_nonempty T with
    | inl ht =>
      letI := ht
      simp only [EntropyConesInGraphHomomorphismProfiles.homDensity_empty_host, le_refl]
    | inr ht =>
      letI := ht
      exact h T H
  · intro h T _ _ H
    exact h T H

#print axioms homDensity_le_iff_finite

end
end Graphon
end EntropyConesInGraphHomomorphismProfiles
