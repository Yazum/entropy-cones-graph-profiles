import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonDefinitions
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteMeasure
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteGraphProfiles

/-! # Every nonempty finite simple host is represented by an actual graphon -/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

namespace EntropyConesInGraphHomomorphismProfiles
namespace Graphon

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Pull back the adjacency indicator along a measurable finite-valued map. -/
def ofFiniteLabel (G : SimpleGraph V) (f : unitInterval → V) (hf : Measurable f) : Graphon where
  val x y := if G.Adj (f x) (f y) then 1 else 0
  symm x y := by simp only [G.adj_comm]
  aestronglyMeasurable :=
    ((measurable_of_finite (fun z : V × V => if G.Adj z.1 z.2 then (1 : ℝ) else 0)).comp
      (hf.prodMap hf)).aestronglyMeasurable
  nonneg x y := by split_ifs <;> norm_num
  le_one x y := by split_ifs <;> norm_num

theorem edgeProduct_ofFiniteLabel (H : SimpleGraph U) (G : SimpleGraph V)
    (f : unitInterval → V) (hf : Measurable f) (x : U → unitInterval) :
    (ofFiniteLabel G f hf).edgeProduct H x =
      if ∀ u v, H.Adj u v → G.Adj (f (x u)) (f (x v)) then 1 else 0 := by
  classical
  by_cases h : ∀ u v, H.Adj u v → G.Adj (f (x u)) (f (x v))
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      change (if G.Adj (f (x u)) (f (x v)) then (1 : ℝ) else 0) = 1
      exact if_pos (h u v (by simpa using he))
  · rw [if_neg h]
    push Not at h
    obtain ⟨u, v, huv, hG⟩ := h
    apply Finset.prod_eq_zero (i := s(u, v))
    · simpa using huv
    · change (if G.Adj (f (x u)) (f (x v)) then (1 : ℝ) else 0) = 0
      exact if_neg hG

theorem homDensity_ofFiniteLabel [Nonempty V] (H : SimpleGraph U) (G : SimpleGraph V)
    (f : unitInterval → V) (hf : MeasurePreserving f volume (uniformOn Set.univ)) :
    (ofFiniteLabel G f hf.measurable).homDensity H =
      EntropyConesInGraphHomomorphismProfiles.homDensity H G := by
  let a : (U → V) → ℝ := fun y => if ∀ u v, H.Adj u v → G.Adj (y u) (y v) then 1 else 0
  have hm := measurePreserving_pi (fun _ : U => (volume : Measure unitInterval))
    (fun _ : U => uniformOn (Set.univ : Set V)) (fun _ => hf)
  have ha : AEStronglyMeasurable a
      (Measure.pi (fun _ : U => uniformOn (Set.univ : Set V))) := .of_discrete
  calc
    _ = ∫ x : U → unitInterval, a (fun u => f (x u))
        ∂Measure.pi (fun _ : U => volume) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (edgeProduct_ofFiniteLabel H G f hf.measurable)
    _ = ∫ y : U → V, a y ∂Measure.pi (fun _ : U => uniformOn (Set.univ : Set V)) := by
      rw [← hm.map_eq] at ha ⊢
      exact (integral_map hm.measurable.aemeasurable ha).symm
    _ = _ := by
      rw [integral_pi_uniformOn_univ]
      simp only [EntropyConesInGraphHomomorphismProfiles.homDensity, Nat.card_eq_fintype_card,
        homCount_eq_sum, a]

/-- A single graphon represents a finite host for every finite source graph. -/
def ofFinite [Nonempty V] (G : SimpleGraph V) : Graphon :=
  ofFiniteLabel G (finiteUniformLabel V) (measurable_finiteUniformLabel V)

theorem homDensity_ofFinite [Nonempty V] (H : SimpleGraph U) (G : SimpleGraph V) :
    (ofFinite G).homDensity H = EntropyConesInGraphHomomorphismProfiles.homDensity H G :=
  homDensity_ofFiniteLabel H G (finiteUniformLabel V) (measurePreserving_finiteUniformLabel V)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- No measurable structure on the finite host is an additional assumption. -/
theorem exists_represents_finite [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Graphon, ∀ (U : Type) [Fintype U] (H : SimpleGraph U),
      W.homDensity H = EntropyConesInGraphHomomorphismProfiles.homDensity H G := by
  letI : MeasurableSpace V := ⊤
  exact ⟨ofFinite G, fun _ _ H => homDensity_ofFinite H G⟩

#print axioms homDensity_ofFinite
#print axioms exists_represents_finite

end
end Graphon
end EntropyConesInGraphHomomorphismProfiles

