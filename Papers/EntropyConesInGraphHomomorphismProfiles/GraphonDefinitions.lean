import Papers.EntropyConesInGraphHomomorphismProfiles.ProductSamplingMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # All measurable graphons and their genuine homomorphism integrals

The square-measurability field is an a.e. condition, so no Borel representative
or continuity assumption is imposed on a Lebesgue measurable graphon.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

/-- A symmetric [0,1]-valued kernel on the Lebesgue unit interval. -/
structure Graphon where
  val : unitInterval → unitInterval → ℝ
  symm : ∀ x y, val x y = val y x
  aestronglyMeasurable : AEStronglyMeasurable (fun z : unitInterval × unitInterval => val z.1 z.2)
    ((volume : Measure unitInterval).prod volume)
  nonneg : ∀ x y, 0 ≤ val x y
  le_one : ∀ x y, val x y ≤ 1

namespace Graphon

instance : CoeFun Graphon (fun _ => unitInterval → unitInterval → ℝ) := ⟨Graphon.val⟩

/-- Every symmetric measurable map into [0,1] is included. -/
def ofMeasurable (W : unitInterval → unitInterval → ℝ)
    (hW : Measurable (fun z : unitInterval × unitInterval => W z.1 z.2))
    (hs : ∀ x y, W x y = W y x) (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1) : Graphon :=
  ⟨W, hs, hW.aestronglyMeasurable, h0, h1⟩

variable {V : Type*}

def edgeValue (W : Graphon) (x : V → unitInterval) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => W (x u) (x v), fun u v => W.symm (x u) (x v)⟩

@[simp] theorem edgeValue_mk (W : Graphon) (x : V → unitInterval) (u v : V) :
    W.edgeValue x s(u, v) = W (x u) (x v) := rfl

theorem edgeValue_nonneg (W : Graphon) (x : V → unitInterval) (e : Sym2 V) :
    0 ≤ W.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact W.nonneg (x u) (x v)

theorem edgeValue_le_one (W : Graphon) (x : V → unitInterval) (e : Sym2 V) :
    W.edgeValue x e ≤ 1 := by
  induction e using Sym2.inductionOn with
  | hf u v => exact W.le_one (x u) (x v)

variable [Fintype V]

def edgeProduct (W : Graphon) (H : SimpleGraph V) (x : V → unitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.edgeValue x e

def homDensity (W : Graphon) (H : SimpleGraph V) : ℝ :=
  ∫ x : V → unitInterval, W.edgeProduct H x ∂Measure.pi (fun _ : V => volume)

theorem edgeProduct_nonneg (W : Graphon) (H : SimpleGraph V) (x : V → unitInterval) :
    0 ≤ W.edgeProduct H x :=
  Finset.prod_nonneg (fun e _ => W.edgeValue_nonneg x e)

theorem edgeProduct_le_one (W : Graphon) (H : SimpleGraph V) (x : V → unitInterval) :
    W.edgeProduct H x ≤ 1 :=
  Finset.prod_le_one (fun e _ => W.edgeValue_nonneg x e) (fun e _ => W.edgeValue_le_one x e)

theorem edgeValue_aestronglyMeasurable (W : Graphon) (H : SimpleGraph V)
    (e : Sym2 V) (he : e ∈ H.edgeSet) :
    AEStronglyMeasurable (fun x : V → unitInterval => W.edgeValue x e)
      (Measure.pi (fun _ : V => volume)) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : H.Adj u v := he
    exact W.aestronglyMeasurable.comp_measurePreserving
      (sampling_measurePreserving_pair volume u v huv.ne)

theorem edgeProduct_aestronglyMeasurable (W : Graphon) (H : SimpleGraph V) :
    AEStronglyMeasurable (W.edgeProduct H) (Measure.pi (fun _ : V => volume)) := by
  exact H.edgeFinset.aestronglyMeasurable_fun_prod
    (fun e he => W.edgeValue_aestronglyMeasurable H e (SimpleGraph.mem_edgeFinset.mp he))

theorem edgeProduct_integrable (W : Graphon) (H : SimpleGraph V) :
    Integrable (W.edgeProduct H) (Measure.pi (fun _ : V => volume)) := by
  apply (integrable_const (1 : ℝ)).mono' (W.edgeProduct_aestronglyMeasurable H)
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (W.edgeProduct_nonneg H x)] using
    W.edgeProduct_le_one H x

theorem homDensity_nonneg (W : Graphon) (H : SimpleGraph V) : 0 ≤ W.homDensity H :=
  integral_nonneg (W.edgeProduct_nonneg H)

theorem homDensity_le_one (W : Graphon) (H : SimpleGraph V) : W.homDensity H ≤ 1 := by
  have hh := integral_mono (W.edgeProduct_integrable H) (integrable_const (1 : ℝ))
    (W.edgeProduct_le_one H)
  simpa only [integral_const, probReal_univ, one_smul] using hh

/-- Constant graphons, including the two endpoint kernels. -/
def const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Graphon where
  val := fun _ _ => c
  symm := fun _ _ => rfl
  aestronglyMeasurable := aestronglyMeasurable_const
  nonneg := fun _ _ => hc0
  le_one := fun _ _ => hc1

omit [Fintype V] in
@[simp] theorem edgeValue_const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x : V → unitInterval) (e : Sym2 V) : (const c hc0 hc1).edgeValue x e = c := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

@[simp] theorem edgeProduct_const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (H : SimpleGraph V) (x : V → unitInterval) :
    (const c hc0 hc1).edgeProduct H x = c ^ H.edgeFinset.card := by
  simp only [edgeProduct, edgeValue_const, Finset.prod_const]

@[simp] theorem homDensity_const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (H : SimpleGraph V) : (const c hc0 hc1).homDensity H = c ^ H.edgeFinset.card := by
  simp only [homDensity, edgeProduct_const, integral_const, probReal_univ, one_smul]

end Graphon

#print axioms Graphon.edgeProduct_integrable
#print axioms Graphon.homDensity_const

end

end EntropyConesInGraphHomomorphismProfiles
