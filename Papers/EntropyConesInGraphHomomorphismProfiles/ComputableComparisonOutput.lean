import Papers.EntropyConesInGraphHomomorphismProfiles.ComputableCompiledGraphs
import Papers.EntropyConesInGraphHomomorphismProfiles.CompiledComparisonGraphs
import Mathlib.Logic.Equiv.Finset

/-! # Executable output graphs for rational information inequalities -/

namespace EntropyConesInGraphHomomorphismProfiles

variable {p : ℕ} {V : Type}

instance profileAttachmentIndex_encodable (a : ProfileIndex (Fin p)) :
    Encodable (ProfileAttachmentIndex p a) := by
  rcases a with u | (A | j) <;> dsimp [ProfileAttachmentIndex] <;> infer_instance

instance profileAttachmentInterfaces_decidable [DecidableEq V]
    (r : Fin p ↪ V) (a : ProfileIndex (Fin p)) (j : ProfileAttachmentIndex p a) :
    DecidablePred (· ∈ profileAttachmentInterfaces r a j) := by
  rcases a with u | (A | t)
  · exact j.elim
  · exact singleRootSet_decidable r A.val
  · exact singleRootSet_decidable r j.1.val

instance profileBlockInterfaces_decidable [DecidableEq V]
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) (b : ProfileBlock n)
    (j : ProfileAttachmentIndex p b.1) :
    DecidablePred (· ∈ profileBlockInterfaces r n b j) :=
  profileAttachmentInterfaces_decidable r b.1 j

/-- Actual finite Boolean output for any prescribed multiplicities. -/
def compiledCode [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) : FiniteGraphCode :=
  ComputableCompiledGraphs.withSparesCode A (profileBlockInterfaces r n) H

/-- The computed code is isomorphic to the mathematical compiled graph. -/
noncomputable def compiledCodeIso [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (n : ProfileIndex (Fin p) → ℕ) :
    (compiledCode H A r n).graph ≃g compiledGraph H A r n :=
  ComputableCompiledGraphs.withSparesCodeIso A (profileBlockInterfaces r n) H

/-- The left monomial's graph, computed from the input rational coefficients. -/
def compiledLeftCode [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  compiledCode H A r (RationalMonomial.leftMultiplicity (comparisonCoefficients g))

/-- The right monomial's graph, computed from the input rational coefficients. -/
def compiledRightCode [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode :=
  compiledCode H A r (RationalMonomial.rightMultiplicity (comparisonCoefficients g))

noncomputable def compiledLeftCodeIso [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) :
    (compiledLeftCode H A r g).graph ≃g compiledLeftGraph H A r g :=
  compiledCodeIso H A r _

noncomputable def compiledRightCodeIso [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) :
    (compiledRightCode H A r g).graph ≃g compiledRightGraph H A r g :=
  compiledCodeIso H A r _

/-- Paper orientation: the right monomial supplies F, and the left supplies G. -/
def comparisonGraphCodes [Fintype V] [Encodable V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Set V) [DecidablePred (· ∈ A)]
    (r : Fin p ↪ V) (g : NonemptySubset (Fin p) → ℚ) : FiniteGraphCode × FiniteGraphCode :=
  (compiledRightCode H A r g, compiledLeftCode H A r g)

section Invariants
variable [Fintype V] [Encodable V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]
variable (A : Set V) [DecidablePred (· ∈ A)] (r : Fin p ↪ V)
variable (n : ProfileIndex (Fin p) → ℕ)

theorem compiledCode_order :
    (compiledCode H A r n).order = Nat.card (CompiledVertex A r n) := by
  simp only [compiledCode, ComputableCompiledGraphs.withSparesCode,
    ComputableCompiledGraphs.code, FiniteGraphCode.ofGraph_order, Nat.card_eq_fintype_card]

theorem compiledCode_edgeSet_ncard :
    (compiledCode H A r n).graph.edgeSet.ncard = (compiledGraph H A r n).edgeSet.ncard := by
  exact Nat.card_congr (compiledCodeIso H A r n).mapEdgeSet

theorem compiledCode_homCount {W : Type*} (G : SimpleGraph W) :
    homCount (compiledCode H A r n).graph G = homCount (compiledGraph H A r n) G :=
  homCount_source_iso _ _ _ (compiledCodeIso H A r n)

theorem compiledCode_homDensity {W : Type*} (G : SimpleGraph W) :
    homDensity (compiledCode H A r n).graph G = homDensity (compiledGraph H A r n) G :=
  homDensity_source_iso _ _ _ (compiledCodeIso H A r n)

end Invariants

#print axioms compiledCodeIso
#print axioms compiledLeftCodeIso
#print axioms compiledRightCodeIso
#print axioms compiledCode_edgeSet_ncard
#print axioms compiledCode_homDensity

end EntropyConesInGraphHomomorphismProfiles


