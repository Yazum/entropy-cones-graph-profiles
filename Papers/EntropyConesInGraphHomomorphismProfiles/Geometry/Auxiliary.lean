import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.SignProjection

/-! # Polynomial descriptions with finitely many real witnesses -/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

def Auxiliary {I : Type} (S : Set (I → ℝ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (T : Set (I ⊕ J → ℝ)), Applications.Semialgebraic T ∧
    ∀ x, x ∈ S ↔ ∃ z : J → ℝ, Sum.elim x z ∈ T

end EntropyConesInGraphHomomorphismProfiles.Geometry
