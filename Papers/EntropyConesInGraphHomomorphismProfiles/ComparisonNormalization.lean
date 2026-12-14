import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteGraphProfiles
import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Edge normalization of the actual density comparison

Equal positive edge counts make the manuscript's normalized comparison
equivalent to the unnormalized comparison, including zero densities.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- The instance-independent finite edge count is exactly the usual edge-finset
cardinality; this avoids imposing an enumeration choice on normalization. -/
theorem edgeSet_ncard_eq_edgeFinset_card {V : Type*} [Fintype V] (F : SimpleGraph V) :
    F.edgeSet.ncard = F.edgeFinset.card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

theorem equalEdges_normalized_le_iff {x y : ℝ} {e f : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e) (hef : e = f) :
    x ^ ((e : ℝ)⁻¹) ≤ y ^ ((f : ℝ)⁻¹) ↔ x ≤ y := by
  subst f
  exact Real.rpow_le_rpow_iff hx hy (inv_pos.mpr (by exact_mod_cast he))

theorem equalEdges_normalized_lt_iff {x y : ℝ} {e f : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e) (hef : e = f) :
    x ^ ((e : ℝ)⁻¹) < y ^ ((f : ℝ)⁻¹) ↔ x < y := by
  subst f
  exact Real.rpow_lt_rpow_iff hx hy (inv_pos.mpr (by exact_mod_cast he))

def normalizedHomDensity {V W : Type*} [Fintype V]
    (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  homDensity F G ^ ((F.edgeSet.ncard : ℝ)⁻¹)

def normalizedGraphonDensity {V : Type*} [Fintype V]
    (F : SimpleGraph V) (W : Graphon) : ℝ :=
  W.homDensity F ^ ((F.edgeSet.ncard : ℝ)⁻¹)

variable {V U W : Type*} [Fintype V] [Fintype U]

theorem normalizedHomDensity_le_iff (F : SimpleGraph V) (G : SimpleGraph U)
    (H : SimpleGraph W) (he : 0 < F.edgeSet.ncard)
    (hef : F.edgeSet.ncard = G.edgeSet.ncard) :
    normalizedHomDensity F H ≤ normalizedHomDensity G H ↔ homDensity F H ≤ homDensity G H := by
  exact equalEdges_normalized_le_iff (homDensity_nonneg F H) (homDensity_nonneg G H) he hef

theorem normalizedHomDensity_lt_iff (F : SimpleGraph V) (G : SimpleGraph U)
    (H : SimpleGraph W) (he : 0 < F.edgeSet.ncard)
    (hef : F.edgeSet.ncard = G.edgeSet.ncard) :
    normalizedHomDensity F H < normalizedHomDensity G H ↔ homDensity F H < homDensity G H := by
  exact equalEdges_normalized_lt_iff (homDensity_nonneg F H) (homDensity_nonneg G H) he hef

theorem normalizedGraphonDensity_le_iff (F : SimpleGraph V) (G : SimpleGraph U)
    (W : Graphon) (he : 0 < F.edgeSet.ncard)
    (hef : F.edgeSet.ncard = G.edgeSet.ncard) :
    normalizedGraphonDensity F W ≤ normalizedGraphonDensity G W ↔ W.homDensity F ≤ W.homDensity G := by
  exact equalEdges_normalized_le_iff (W.homDensity_nonneg F) (W.homDensity_nonneg G) he hef

theorem normalizedGraphonDensity_lt_iff (F : SimpleGraph V) (G : SimpleGraph U)
    (W : Graphon) (he : 0 < F.edgeSet.ncard)
    (hef : F.edgeSet.ncard = G.edgeSet.ncard) :
    normalizedGraphonDensity F W < normalizedGraphonDensity G W ↔ W.homDensity F < W.homDensity G := by
  exact equalEdges_normalized_lt_iff (W.homDensity_nonneg F) (W.homDensity_nonneg G) he hef

end

#print axioms normalizedHomDensity_le_iff
#print axioms normalizedGraphonDensity_le_iff

end EntropyConesInGraphHomomorphismProfiles



