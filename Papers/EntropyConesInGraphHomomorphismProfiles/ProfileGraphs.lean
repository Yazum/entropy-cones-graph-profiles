import Papers.EntropyConesInGraphHomomorphismProfiles.RootGroups
import Papers.EntropyConesInGraphHomomorphismProfiles.ProfileCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.NormalizedTemplateMoments
import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateConnectivity
import Papers.EntropyConesInGraphHomomorphismProfiles.LogProfiles

/-! # The actual family H, D_A, T_1, T_2

There are exactly 2^p+2 indexed observations before removal of duplicates.
Positive observations are equivalent to positive H count. The shared root
sets have their exact cardinalities, yielding the claimed connectivity bound.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

def profileVertex (r : (I × Fin k) ↪ V) : ProfileIndex I → Type
  | Sum.inl _ => V
  | Sum.inr (Sum.inl A) => TemplateGluing.Vertex (fun _ : Unit => rootGroupSet r A.1)
  | Sum.inr (Sum.inr j) =>
      TemplateGluing.Vertex (fun q : NonemptySubset I × Fin (j.1 + 1) => rootGroupSet r q.1.1)

instance profileVertex_fintype (r : (I × Fin k) ↪ V) (a : ProfileIndex I) :
    Fintype (profileVertex r a) := by
  rcases a with _ | (A | j) <;> dsimp [profileVertex] <;> infer_instance

def profileGraph (H : SimpleGraph V) (r : (I × Fin k) ↪ V) (a : ProfileIndex I) :
    SimpleGraph (profileVertex r a) :=
  match a with
  | Sum.inl _ => H
  | Sum.inr (Sum.inl A) => TemplateGluing.doubleGraph H (rootGroupSet r A.1)
  | Sum.inr (Sum.inr j) =>
      TemplateGluing.momentGraph H (fun A : NonemptySubset I => rootGroupSet r A.1) (j.1 + 1)

theorem profileGraph_positive_iff (H : SimpleGraph V) (r : (I × Fin k) ↪ V)
    (G : SimpleGraph W) :
    PositiveProfile (profileGraph H r) G ↔ 0 < homCount H G := by
  constructor
  · intro hp
    exact hp (Sum.inl ())
  · intro hM a
    rcases a with u | (A | j)
    · exact hM
    · exact (TemplateGluing.homCount_gluing_pos_iff H _ G).mpr hM
    · exact (TemplateGluing.homCount_gluing_pos_iff H _ G).mpr hM

omit [Fintype I] in
theorem rootGroupSet_ncard_ge (r : (I × Fin k) ↪ V) (A : NonemptySubset I) :
    k ≤ (rootGroupSet r A.1).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootGroupSet]
  have hA : 1 ≤ A.1.card := Finset.card_pos.mpr A.2
  simpa using Nat.mul_le_mul_left k hA

omit [Fintype I] in
theorem profileGraph_vertexConnectedAtLeast (H : SimpleGraph V)
    (r : (I × Fin k) ↪ V) (hH : VertexConnectedAtLeast H k) (a : ProfileIndex I) :
    VertexConnectedAtLeast (profileGraph H r a) k := by
  rcases a with u | (A | j)
  · exact hH
  · exact TemplateGluing.vertexConnectedAtLeast H _ k hH
      (fun _ => rootGroupSet_ncard_ge r A)
  · exact TemplateGluing.vertexConnectedAtLeast H _ k hH
      (fun q => rootGroupSet_ncard_ge r q.1)

/-- The exact cardinality before optional duplicate deletion, hence also the
source's upper bound on distinct observed graphs. -/
theorem profileGraph_observation_count :
    Fintype.card (ProfileIndex I) = 2 ^ Fintype.card I + 2 :=
  profileIndex_card

end

#print axioms profileGraph_positive_iff
#print axioms profileGraph_vertexConnectedAtLeast
#print axioms profileGraph_observation_count

end EntropyConesInGraphHomomorphismProfiles

