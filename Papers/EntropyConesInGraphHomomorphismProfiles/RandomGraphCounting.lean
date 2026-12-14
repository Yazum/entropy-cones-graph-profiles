import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteEndomorphisms
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card

/-!
# Uniform finite random graphs and fixed edge prescriptions

A graph is encoded by the subset of its nondiagonal unordered pairs. Uniform
counting on these codes is the independent fair-edge model. All sample points
remain ordinary unweighted loop-free graphs.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V E : Type*}

abbrev EdgeCoordinate (V : Type*) := ↥((Sym2.diagSet : Set (Sym2 V))ᶜ)

/-- The complete set of independent binary edge coordinates of a simple graph. -/
noncomputable def graphCodesEquiv (V : Type*) : SimpleGraph V ≃ Set (EdgeCoordinate V) where
  toFun G := {e | e.val ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    have h : Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet} = G.edgeSet := by
      ext e
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet}) = G
    rw [h, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv s := by
    ext e
    change e.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' s)).edgeSet ↔ e ∈ s
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨a, ha, he⟩, _⟩
      exact (Subtype.ext he) ▸ ha
    · intro he
      exact ⟨⟨e, he, rfl⟩, e.property⟩

theorem card_edgeCoordinate [Finite V] :
    Nat.card (EdgeCoordinate V) = (Nat.card V).choose 2 := by
  letI := Fintype.ofFinite V
  simpa only [Fintype.card_eq_nat_card] using (Sym2.card_diagSet_compl (α := V))

theorem card_graphs_eq_pow_coordinates [Finite V] :
    Nat.card (SimpleGraph V) = 2 ^ Nat.card (EdgeCoordinate V) := by
  letI := Fintype.ofFinite V
  calc
    Nat.card (SimpleGraph V) = Nat.card (Set (EdgeCoordinate V)) :=
      Nat.card_congr (graphCodesEquiv V)
    _ = 2 ^ Nat.card (EdgeCoordinate V) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_set]

theorem card_graphs [Finite V] :
    Nat.card (SimpleGraph V) = 2 ^ (Nat.card V).choose 2 := by
  rw [card_graphs_eq_pow_coordinates, card_edgeCoordinate]

/-- Agreement on the specified coordinates; values outside them are free. -/
def PatternAgreement (coords pattern s : Set E) : Prop :=
  ∀ e ∈ coords, (e ∈ s ↔ e ∈ pattern)

noncomputable def matchingSubsetsEquiv (coords pattern : Set E) :
    {s : Set E // PatternAgreement coords pattern s} ≃ Set ↥(coordsᶜ) where
  toFun s := {e | e.val ∈ s.val}
  invFun t := ⟨{e | if he : e ∈ coords then e ∈ pattern else (⟨e, he⟩ : ↥(coordsᶜ)) ∈ t},
    by intro e he; simp only [Set.mem_setOf_eq, dif_pos he]⟩
  left_inv s := by
    apply Subtype.ext
    ext e
    by_cases he : e ∈ coords
    · simpa only [Set.mem_setOf_eq, dif_pos he] using (s.property e he).symm
    · simp only [Set.mem_setOf_eq, dif_neg he]
  right_inv t := by
    ext e
    simp only [Set.mem_setOf_eq, dif_neg e.property]

theorem card_matchingSubsets [Finite E] (coords pattern : Set E) :
    Nat.card {s : Set E // PatternAgreement coords pattern s} =
      2 ^ (Nat.card E - coords.ncard) := by
  letI := Fintype.ofFinite E
  calc
    _ = Nat.card (Set ↥(coordsᶜ)) := Nat.card_congr (matchingSubsetsEquiv coords pattern)
    _ = 2 ^ Nat.card ↥(coordsᶜ) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_set]
    _ = _ := by rw [Nat.card_coe_set_eq, Set.ncard_compl]

def Prescribes (coords pattern : Set (EdgeCoordinate V)) (G : SimpleGraph V) : Prop :=
  PatternAgreement coords pattern (graphCodesEquiv V G)

noncomputable def prescribedGraphsEquiv (coords pattern : Set (EdgeCoordinate V)) :
    {G : SimpleGraph V // Prescribes coords pattern G} ≃
      {s : Set (EdgeCoordinate V) // PatternAgreement coords pattern s} where
  toFun G := ⟨graphCodesEquiv V G.val, G.property⟩
  invFun s := ⟨(graphCodesEquiv V).symm s.val, by
    simpa only [Prescribes, Equiv.apply_symm_apply] using s.property⟩
  left_inv G := Subtype.ext ((graphCodesEquiv V).symm_apply_apply G.val)
  right_inv s := Subtype.ext ((graphCodesEquiv V).apply_symm_apply s.val)

theorem card_prescribedGraphs [Finite V] (coords pattern : Set (EdgeCoordinate V)) :
    Nat.card {G : SimpleGraph V // Prescribes coords pattern G} =
      2 ^ (Nat.card (EdgeCoordinate V) - coords.ncard) := by
  rw [Nat.card_congr (prescribedGraphsEquiv coords pattern), card_matchingSubsets]

/-- Uniform probability of an event on the finite space of ordinary simple graphs. -/
noncomputable def probability (P : SimpleGraph V → Prop) : ℝ :=
  (Nat.card {G : SimpleGraph V // P G} : ℝ) / (Nat.card (SimpleGraph V) : ℝ)

theorem probability_prescribes [Finite V] (coords pattern : Set (EdgeCoordinate V)) :
    probability (Prescribes coords pattern) = ((2 : ℝ) ^ coords.ncard)⁻¹ := by
  rw [probability, card_prescribedGraphs, card_graphs_eq_pow_coordinates]
  push_cast
  rw [inv_eq_one_div, div_eq_div_iff (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))]
  rw [one_mul, ← pow_add, Nat.sub_add_cancel coords.ncard_le_card]

theorem probability_prescribes_pos [Finite V] (coords pattern : Set (EdgeCoordinate V)) :
    0 < probability (Prescribes coords pattern) := by
  rw [probability_prescribes]
  positivity

variable {W : Type*}

/-- Injecting vertices injects the potential unordered edge coordinates. -/
def edgeCoordinateMap (e : V ↪ W) : EdgeCoordinate V ↪ EdgeCoordinate W where
  toFun x := ⟨Sym2.map e x.val, (Sym2.isDiag_map e.injective).not.mpr x.property⟩
  inj' _ _ h := Subtype.ext (e.sym2Map.injective (congrArg Subtype.val h))

/-- Exact agreement with a fixed finite induced graph at prescribed distinct vertices. -/
theorem prescribes_induced_iff (e : V ↪ W) (P : SimpleGraph V) (G : SimpleGraph W) :
    Prescribes (Set.range (edgeCoordinateMap e))
      (edgeCoordinateMap e '' graphCodesEquiv V P) G ↔
      ∀ u v, G.Adj (e u) (e v) ↔ P.Adj u v := by
  have himage (x : EdgeCoordinate V) :
      edgeCoordinateMap e x ∈ edgeCoordinateMap e '' graphCodesEquiv V P ↔
        x ∈ graphCodesEquiv V P := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (edgeCoordinateMap e).injective hxy ▸ hy
    · exact fun h => ⟨x, h, rfl⟩
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst v
      simp
    · let x : EdgeCoordinate V := ⟨s(u, v), by simpa using huv⟩
      have hx := h (edgeCoordinateMap e x) ⟨x, rfl⟩
      rw [himage] at hx
      exact hx
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    rw [himage]
    obtain ⟨y, hy⟩ := y
    induction y using Sym2.inductionOn with
    | hf u v => exact h u v

theorem probability_induced_pattern [Finite V] [Finite W]
    (e : V ↪ W) (P : SimpleGraph V) :
    probability (fun G : SimpleGraph W => ∀ u v, G.Adj (e u) (e v) ↔ P.Adj u v) =
      ((2 : ℝ) ^ (Nat.card V).choose 2)⁻¹ := by
  have hevent :
      (fun G : SimpleGraph W => ∀ u v, G.Adj (e u) (e v) ↔ P.Adj u v) =
        Prescribes (Set.range (edgeCoordinateMap e))
          (edgeCoordinateMap e '' graphCodesEquiv V P) := by
    funext G
    exact propext (prescribes_induced_iff e P G).symm
  rw [hevent, probability_prescribes,
    Set.ncard_range_of_injective (edgeCoordinateMap e).injective, card_edgeCoordinate]

theorem probability_induced_pattern_pos [Finite V] [Finite W]
    (e : V ↪ W) (P : SimpleGraph V) :
    0 < probability (fun G : SimpleGraph W => ∀ u v, G.Adj (e u) (e v) ↔ P.Adj u v) := by
  rw [probability_induced_pattern]
  positivity

theorem probability_nonneg (P : SimpleGraph V → Prop) : 0 ≤ probability P := by
  unfold probability
  positivity

theorem probability_mono [Finite V] {P Q : SimpleGraph V → Prop}
    (h : ∀ G, P G → Q G) : probability P ≤ probability Q := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast (Set.ncard_le_ncard (show {G | P G} ⊆ {G | Q G} from h))
  · positivity

theorem probability_union_le [Finite V] (P Q : SimpleGraph V → Prop) :
    probability (fun G => P G ∨ Q G) ≤ probability P + probability Q := by
  rw [probability, probability, probability, ← add_div]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast (Set.ncard_union_le {G | P G} {G | Q G})
  · positivity

theorem probability_false : probability (fun _ : SimpleGraph V => False) = 0 := by
  simp [probability]

theorem probability_exists_mem_le_sum [Finite V] {T : Type*}
    (s : Finset T) (P : T → SimpleGraph V → Prop) :
    probability (fun G => ∃ t ∈ s, P t G) ≤ ∑ t ∈ s, probability (P t) := by
  induction s using Finset.induction_on with
  | empty => simp [probability_false]
  | @insert t s hts ih =>
    have hevent : (fun G => ∃ i ∈ insert t s, P i G) =
        (fun G => P t G ∨ ∃ i ∈ s, P i G) := by
      funext G
      simp only [Finset.mem_insert, exists_eq_or_imp]
    rw [hevent, Finset.sum_insert hts]
    exact (probability_union_le _ _).trans (add_le_add (le_refl _) ih)

theorem probability_exists_le_sum [Finite V] {T : Type*} [Fintype T]
    (P : T → SimpleGraph V → Prop) :
    probability (fun G => ∃ t, P t G) ≤ ∑ t, probability (P t) := by
  simpa only [Finset.mem_univ, true_and] using probability_exists_mem_le_sum Finset.univ P

/-- A bad-event bound smaller than the probability of a fixed prescription gives
an actual graph satisfying the prescription and avoiding every bad event. -/
theorem exists_prescribed_not_bad [Finite V] (coords pattern : Set (EdgeCoordinate V))
    (Bad : SimpleGraph V → Prop)
    (hbad : probability Bad < ((2 : ℝ) ^ coords.ncard)⁻¹) :
    ∃ G, Prescribes coords pattern G ∧ ¬Bad G := by
  by_contra h
  have hsub : ∀ G, Prescribes coords pattern G → Bad G := by
    simpa only [not_exists, not_and, Classical.not_not] using h
  have hle := probability_mono hsub
  rw [probability_prescribes] at hle
  exact hbad.not_ge hle

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

