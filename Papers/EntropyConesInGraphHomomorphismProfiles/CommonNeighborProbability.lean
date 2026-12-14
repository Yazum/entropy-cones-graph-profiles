import Papers.EntropyConesInGraphHomomorphismProfiles.BinaryPairCounting
import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionProbability
import Papers.EntropyConesInGraphHomomorphismProfiles.TemplateConnectivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Common-neighbor bounds for connectivity after deletion

For the connectivity part of the source's random existence proof we use the
standard stronger condition that every two surviving vertices have a common
neighbor. For a fixed deleted set and two endpoints the edge pairs belonging
to distinct candidate neighbors are disjoint. Their failure probability is
therefore exactly `(3/4)^number_of_candidates`, by finite counting.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*}

abbrev CandidateNeighbors (D : Finset V) (u v : V) :=
  {w : V // w ∉ insert u (insert v D)}

def endpointEmbedding (u v : V) (huv : u ≠ v) : Bool ↪ V where
  toFun b := if b then v else u
  inj' b c h := by
    cases b <;> cases c <;> simp_all

theorem candidate_ne_endpoint (D : Finset V) (u v : V) (huv : u ≠ v)
    (w : CandidateNeighbors D u v) (b : Bool) :
    endpointEmbedding u v huv b ≠ w.val := by
  have hw : w.val ≠ u ∧ w.val ≠ v ∧ w.val ∉ D := by
    simpa only [Finset.mem_insert, not_or] using w.property
  cases b
  · exact hw.1.symm
  · exact hw.2.1.symm

/-- The two edges at each candidate, with no coordinate shared by two tests. -/
def candidateEdgeCoordinates (D : Finset V) (u v : V) (huv : u ≠ v) :
    CandidateNeighbors D u v × Bool ↪ EdgeCoordinate V where
  toFun p := ⟨s(endpointEmbedding u v huv p.2, p.1.val), by
    simpa using candidate_ne_endpoint D u v huv p.1 p.2⟩
  inj' p q h := by
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases hh with h | h
    · exact Prod.ext (Subtype.ext h.2) ((endpointEmbedding u v huv).injective h.1)
    · exact (candidate_ne_endpoint D u v huv q.1 p.2 h.1).elim

def NoCommonNeighbor (D : Finset V) (u v : V) (G : SimpleGraph V) : Prop :=
  ∀ w : CandidateNeighbors D u v, ¬(G.Adj u w.val ∧ G.Adj v w.val)

theorem noCommonNeighbor_iff_code (D : Finset V) (u v : V) (huv : u ≠ v)
    (G : SimpleGraph V) :
    NoCommonNeighbor D u v G ↔ NoFullPair
      ((candidateEdgeCoordinates D u v huv) ⁻¹' graphCodesEquiv V G) := by
  rfl

theorem probability_noCommonNeighbor [Fintype V]
    (D : Finset V) (u v : V) (huv : u ≠ v) :
    probability (NoCommonNeighbor D u v) =
      (3 / 4 : ℝ) ^ Nat.card (CandidateNeighbors D u v) := by
  rw [probability_eq_subsetProbability]
  have hevent :
      (fun s => NoCommonNeighbor D u v ((graphCodesEquiv V).symm s)) =
      (fun s => NoFullPair ((candidateEdgeCoordinates D u v huv) ⁻¹' s)) := by
    funext s
    apply propext
    simpa only [Equiv.apply_symm_apply] using
      noCommonNeighbor_iff_code D u v huv ((graphCodesEquiv V).symm s)
  rw [hevent, subsetProbability_noFullPair_restrict]

theorem card_candidateNeighbors [Fintype V] (D : Finset V) (u v : V) :
    Nat.card (CandidateNeighbors D u v) =
      Nat.card V - (insert u (insert v D)).card := by
  simp only [CandidateNeighbors, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_coe]

theorem card_le_candidates_add [Fintype V] (D : Finset V) (u v : V) :
    Nat.card V ≤ Nat.card (CandidateNeighbors D u v) + D.card + 2 := by
  rw [card_candidateNeighbors]
  have hle : (insert u (insert v D)).card ≤ Nat.card V := by
    simpa only [Fintype.card_eq_nat_card] using (insert u (insert v D)).card_le_univ
  have h₁ := Finset.card_insert_le u (insert v D)
  have h₂ := Finset.card_insert_le v D
  omega

theorem probability_noCommonNeighbor_le_exp [Fintype V]
    (D : Finset V) (u v : V) (huv : u ≠ v) (k : ℕ)
    (hD : D.card < k) (hn : 2 * (k + 2) ≤ Nat.card V) :
    probability (NoCommonNeighbor D u v) ≤
      Real.exp (Real.log (3 / 4) * (Nat.card V : ℝ) / 2) := by
  have hcount : (Nat.card V : ℝ) / 2 ≤ Nat.card (CandidateNeighbors D u v) := by
    have hc := card_le_candidates_add D u v
    have hD' : (D.card : ℝ) < k := by exact_mod_cast hD
    have hn' : 2 * ((k : ℝ) + 2) ≤ Nat.card V := by exact_mod_cast hn
    have hc' : (Nat.card V : ℝ) ≤ Nat.card (CandidateNeighbors D u v) + D.card + 2 := by
      exact_mod_cast hc
    linarith
  rw [probability_noCommonNeighbor D u v huv]
  calc
    _ = Real.exp ((Nat.card (CandidateNeighbors D u v) : ℝ) * Real.log (3 / 4)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hcount
        (Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)).le
      linarith

abbrev SmallDeletedSets (V : Type*) (k : ℕ) := {D : Finset V // D.card < k}
abbrev DistinctEndpoints (V : Type*) := {p : V × V // p.1 ≠ p.2}

def CommonNeighborFailure (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ D : SmallDeletedSets V k, ∃ p : DistinctEndpoints V,
    NoCommonNeighbor D.val p.val.1 p.val.2 G

theorem vertexConnectedAtLeast_of_no_commonNeighborFailure [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hn : k ≤ Nat.card V)
    (hG : ¬CommonNeighborFailure k G) : VertexConnectedAtLeast G k := by
  intro D hD
  have hex : ∃ x : V, x ∉ D := by
    by_contra h
    have hfull : D = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      exact Classical.not_not.mp (not_exists.mp h x)
    have hc : Nat.card V ≤ D.card := by rw [hfull, Finset.card_univ, Fintype.card_eq_nat_card]
    omega
  obtain ⟨x, hx⟩ := hex
  letI : Nonempty ↥((D : Set V)ᶜ) := ⟨⟨x, hx⟩⟩
  refine ⟨?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    exact SimpleGraph.Reachable.refl _
  · have huv' : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    have hnot : ¬NoCommonNeighbor D u.val v.val G :=
      fun h => hG ⟨⟨D, hD⟩, ⟨(u.val, v.val), huv'⟩, h⟩
    simp only [NoCommonNeighbor, not_forall, Classical.not_not] at hnot
    obtain ⟨w, huw, hvw⟩ := hnot
    have hwD : w.val ∉ D := fun hw => w.property
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    let w' : ↥((D : Set V)ᶜ) := ⟨w.val, hwD⟩
    have h₁ : (G.induce (D : Set V)ᶜ).Adj u w' := huw
    have h₂ : (G.induce (D : Set V)ᶜ).Adj w' v := G.symm hvw
    exact h₁.reachable.trans h₂.reachable

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

