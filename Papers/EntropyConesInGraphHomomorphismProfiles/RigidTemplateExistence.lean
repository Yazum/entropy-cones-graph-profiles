import Papers.EntropyConesInGraphHomomorphismProfiles.RandomRigidityDecay
import Papers.EntropyConesInGraphHomomorphismProfiles.RandomConnectivityDecay

/-!
# Rigid connected templates with a prescribed induced pattern

This proves the source's rigid-template existence lemma for ordinary finite
unweighted simple graphs.  The retraction and automorphism estimates are the
source's random argument; connectivity uses the stronger common-neighbor
condition proved in `CommonNeighborProbability`.  The cofinal graph orders
`t^4` simplify the scalar bounds. No rigidity existence premise is assumed.
-/

open scoped Classical
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*} [Fintype V]

theorem endomorphismRigid_of_no_nontrivial_maps (G : SimpleGraph V)
    (hret : ¬NontrivialRetraction G) (hauto : ¬NontrivialAutomorphism G) :
    EndomorphismRigid G := by
  apply endomorphismRigid_of_no_properRetractions_of_no_automorphisms G
  · refine ⟨fun r => ?_⟩
    have hm : 0 < movedCount r.map := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hid := (movedCount_eq_zero_iff (r.map : V → V)).mp hz
      apply r.proper
      intro x
      exact ⟨x, congrFun hid x⟩
    exact hret ⟨r.map, r.idempotent, hm, fun _ _ h => r.map.map_adj h⟩
  · intro e
    have hm : movedCount e.toEquiv = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      exact hauto ⟨e.toEquiv, hpos, fun _ _ h => e.toHom.map_adj h⟩
    have hid := (movedCount_eq_zero_iff (e.toEquiv : V → V)).mp hm
    ext x
    exact congrFun hid x

def BadTemplate (k : ℕ) (G : SimpleGraph V) : Prop :=
  (NontrivialRetraction G ∨ NontrivialAutomorphism G) ∨ ¬VertexConnectedAtLeast G k

theorem tendsto_probability_badTemplate_fourth (k : ℕ) :
    Tendsto (fun t : ℕ => probability (BadTemplate (V := Fin (t ^ 4)) k))
      atTop (nhds 0) := by
  have hlim := tendsto_probability_bad_endomorphism_fourth.add
    (tendsto_probability_not_vertexConnectedAtLeast_fourth k)
  simp only [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => probability_nonneg _) _ hlim
  exact Eventually.of_forall fun _ => probability_union_le _ _

theorem rigid_connected_of_not_badTemplate (k : ℕ) (G : SimpleGraph V)
    (hG : ¬BadTemplate k G) :
    EndomorphismRigid G ∧ VertexConnectedAtLeast G k := by
  refine ⟨endomorphismRigid_of_no_nontrivial_maps G
    (fun h => hG (Or.inl (Or.inl h))) (fun h => hG (Or.inl (Or.inr h))), ?_⟩
  by_contra h
  exact hG (Or.inr h)

end UniformRandomGraph

open UniformRandomGraph

/-- Any prescribed finite induced graph extends to an arbitrarily large
finite endomorphism-rigid `k`-vertex-connected simple graph. -/
theorem exists_rigid_vertexConnected_induced_extension
    {U : Type*} [Fintype U] (P : SimpleGraph U) (k N : ℕ) :
    ∃ n ≥ N, ∃ H : SimpleGraph (Fin n), ∃ _e : P ↪g H,
      EndomorphismRigid H ∧ VertexConnectedAtLeast H k := by
  let δ : ℝ := ((2 : ℝ) ^ (Nat.card U).choose 2)⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hprob := (tendsto_probability_badTemplate_fourth k).eventually (gt_mem_nhds hδ)
  have hlarge : ∀ᶠ t : ℕ in atTop, max N (Nat.card U) ≤ t ^ 4 :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).eventually
      (eventually_ge_atTop (max N (Nat.card U)))
  obtain ⟨t, htprob, htlarge⟩ := (hprob.and hlarge).exists
  have hsize : Nat.card U ≤ t ^ 4 := (le_max_right _ _).trans htlarge
  obtain ⟨e⟩ : Nonempty (U ↪ Fin (t ^ 4)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_eq_nat_card, Nat.card_fin] using hsize)
  have hex : ∃ H : SimpleGraph (Fin (t ^ 4)),
      (∀ u v, H.Adj (e u) (e v) ↔ P.Adj u v) ∧ ¬BadTemplate k H := by
    by_contra h
    have hsub : ∀ H : SimpleGraph (Fin (t ^ 4)),
        (∀ u v, H.Adj (e u) (e v) ↔ P.Adj u v) → BadTemplate k H := by
      simpa only [not_exists, not_and, Classical.not_not] using h
    have hle := probability_mono hsub
    rw [probability_induced_pattern e P] at hle
    exact htprob.not_ge hle
  obtain ⟨H, hP, hH⟩ := hex
  refine ⟨t ^ 4, (le_max_left _ _).trans htlarge, H,
    ⟨e, fun {u v} => hP u v⟩, ?_⟩
  exact rigid_connected_of_not_badTemplate k H hH

/-- A version with the prescribed graph placed on the initial labeled vertices.
This is the predicate used by a finite exhaustive search. -/
theorem exists_rigid_vertexConnected_initial_extension
    {r : ℕ} (P : SimpleGraph (Fin r)) (k N : ℕ) :
    ∃ n ≥ N, ∃ h : r ≤ n, ∃ H : SimpleGraph (Fin n),
      (∀ u v, H.Adj (Fin.castLE h u) (Fin.castLE h v) ↔ P.Adj u v) ∧
      EndomorphismRigid H ∧ VertexConnectedAtLeast H k := by
  let δ : ℝ := ((2 : ℝ) ^ r.choose 2)⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hprob := (tendsto_probability_badTemplate_fourth k).eventually (gt_mem_nhds hδ)
  have hlarge : ∀ᶠ t : ℕ in atTop, max N r ≤ t ^ 4 :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).eventually
      (eventually_ge_atTop (max N r))
  obtain ⟨t, htprob, htlarge⟩ := (hprob.and hlarge).exists
  have hsize : r ≤ t ^ 4 := (le_max_right _ _).trans htlarge
  let e : Fin r ↪ Fin (t ^ 4) := Fin.castLEEmb hsize
  have hex : ∃ H : SimpleGraph (Fin (t ^ 4)),
      (∀ u v, H.Adj (e u) (e v) ↔ P.Adj u v) ∧ ¬BadTemplate k H := by
    by_contra h
    have hsub : ∀ H : SimpleGraph (Fin (t ^ 4)),
        (∀ u v, H.Adj (e u) (e v) ↔ P.Adj u v) → BadTemplate k H := by
      simpa only [not_exists, not_and, Classical.not_not] using h
    have hle := probability_mono hsub
    rw [probability_induced_pattern e P, Nat.card_fin] at hle
    exact htprob.not_ge hle
  obtain ⟨H, hP, hH⟩ := hex
  exact ⟨t ^ 4, (le_max_left _ _).trans htlarge, hsize, H, hP,
    rigid_connected_of_not_badTemplate k H hH⟩

end EntropyConesInGraphHomomorphismProfiles

