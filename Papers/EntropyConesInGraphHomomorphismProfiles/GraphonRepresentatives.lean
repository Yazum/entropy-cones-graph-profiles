import Papers.EntropyConesInGraphHomomorphismProfiles.GraphonDefinitions

/-! # A.e. graphons, symmetric representatives, and density invariance

The raw integral fixes an arbitrary orientation for each unordered edge.
For a.e. symmetric kernels this is the usual homomorphism integral. The
representative bridge below includes all a.e. symmetric measurable kernels
with a.e. values in [0,1], including arbitrary modifications on null sets.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {V : Type*}

def kernelEdgeValue (K : unitInterval → unitInterval → ℝ) (x : V → unitInterval)
    (e : Sym2 V) : ℝ := K (x e.out.1) (x e.out.2)

theorem kernelEdgeValue_graphon (W : Graphon) (x : V → unitInterval) (e : Sym2 V) :
    kernelEdgeValue W x e = W.edgeValue x e := by
  exact congrArg (W.edgeValue x) e.out_eq

variable [Fintype V]

def kernelEdgeProduct (K : unitInterval → unitInterval → ℝ) (H : SimpleGraph V)
    (x : V → unitInterval) : ℝ := ∏ e ∈ H.edgeFinset, kernelEdgeValue K x e

def kernelHomDensity (K : unitInterval → unitInterval → ℝ) (H : SimpleGraph V) : ℝ :=
  ∫ x : V → unitInterval, kernelEdgeProduct K H x ∂Measure.pi (fun _ : V => volume)

@[simp] theorem kernelEdgeProduct_graphon (W : Graphon) (H : SimpleGraph V)
    (x : V → unitInterval) : kernelEdgeProduct W H x = W.edgeProduct H x := by
  simp only [kernelEdgeProduct, kernelEdgeValue_graphon, Graphon.edgeProduct]

@[simp] theorem kernelHomDensity_graphon (W : Graphon) (H : SimpleGraph V) :
    kernelHomDensity W H = W.homDensity H := by
  simp only [kernelHomDensity, kernelEdgeProduct_graphon, Graphon.homDensity]

/-- A.e. changes on the square preserve every simple-graph edge product a.e. -/
theorem kernelEdgeProduct_ae_congr {K L : unitInterval → unitInterval → ℝ}
    (hKL : (fun z : unitInterval × unitInterval => K z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => L z.1 z.2)) (H : SimpleGraph V) :
    kernelEdgeProduct K H =ᵐ[Measure.pi (fun _ : V => volume)] kernelEdgeProduct L H := by
  have hsingle (e : H.edgeFinset) :
      (fun x : V → unitInterval => kernelEdgeValue K x e.1) =ᵐ[Measure.pi (fun _ : V => volume)]
        (fun x => kernelEdgeValue L x e.1) := by
    have he : s(e.1.out.1, e.1.out.2) ∈ H.edgeSet := by
      have hout : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
      rw [hout]
      exact SimpleGraph.mem_edgeFinset.mp e.2
    have huv : H.Adj e.1.out.1 e.1.out.2 := he
    exact (sampling_measurePreserving_pair volume e.1.out.1 e.1.out.2 huv.ne).quasiMeasurePreserving.ae hKL
  have hall := ae_all_iff.mpr hsingle
  filter_upwards [hall] with x hx
  apply Finset.prod_congr rfl
  intro e he
  exact hx ⟨e, he⟩

/-- No positivity or measurability hypotheses are needed just for a.e. invariance. -/
theorem kernelHomDensity_ae_congr {K L : unitInterval → unitInterval → ℝ}
    (hKL : (fun z : unitInterval × unitInterval => K z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => L z.1 z.2)) (H : SimpleGraph V) :
    kernelHomDensity K H = kernelHomDensity L H :=
  integral_congr_ae (kernelEdgeProduct_ae_congr hKL H)

namespace Graphon

/-- Pointwise symmetric truncation, used only to choose an equivalent representative. -/
def symmetricClamp (K : unitInterval → unitInterval → ℝ) (x y : unitInterval) : ℝ :=
  max 0 (min 1 ((K x y + K y x) / 2))

/-- A bounded symmetric representative of any a.e. measurable kernel. -/
def ofAE (K : unitInterval → unitInterval → ℝ)
    (hK : AEStronglyMeasurable (fun z : unitInterval × unitInterval => K z.1 z.2)
      (volume.prod volume)) : Graphon where
  val := symmetricClamp K
  symm := by intro x y; simp only [symmetricClamp, add_comm]
  aestronglyMeasurable := by
    have hs := hK.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := (volume : Measure unitInterval)) (ν := volume))
    have hc : Continuous (fun z : ℝ × ℝ => max 0 (min 1 ((z.1 + z.2) / 2))) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hK.prodMk hs)
  nonneg := fun _ _ => le_max_left _ _
  le_one := fun _ _ => max_le (by norm_num) (min_le_left _ _)

/-- For an a.e. symmetric [0,1]-valued kernel, the representative agrees a.e. -/
theorem ofAE_ae_eq (K : unitInterval → unitInterval → ℝ)
    (hK : AEStronglyMeasurable (fun z : unitInterval × unitInterval => K z.1 z.2)
      (volume.prod volume))
    (hs : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, K z.1 z.2 = K z.2 z.1)
    (hb : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 1) :
    (fun z : unitInterval × unitInterval => ofAE K hK z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => K z.1 z.2) := by
  filter_upwards [hs, hb] with z hs hb
  have ha : (K z.1 z.2 + K z.2 z.1) / 2 = K z.1 z.2 := by rw [← hs]; ring
  change max 0 (min 1 ((K z.1 z.2 + K z.2 z.1) / 2)) = K z.1 z.2
  rw [ha, min_eq_right hb.2, max_eq_right hb.1]

/-- The standard a.e. graphon convention has exactly the same genuine densities. -/
theorem homDensity_ofAE (K : unitInterval → unitInterval → ℝ)
    (hK : AEStronglyMeasurable (fun z : unitInterval × unitInterval => K z.1 z.2)
      (volume.prod volume))
    (hs : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, K z.1 z.2 = K z.2 z.1)
    (hb : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 1)
    (H : SimpleGraph V) :
    (ofAE K hK).homDensity H = kernelHomDensity K H := by
  rw [← kernelHomDensity_graphon]
  exact kernelHomDensity_ae_congr (ofAE_ae_eq K hK hs hb) H

end Graphon

#print axioms kernelHomDensity_ae_congr
#print axioms Graphon.homDensity_ofAE

end

end EntropyConesInGraphHomomorphismProfiles
