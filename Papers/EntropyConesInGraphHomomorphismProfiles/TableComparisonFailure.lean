import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostLimits
import Papers.EntropyConesInGraphHomomorphismProfiles.UnconditionalComparison

/-! # A strict relative-entropy failure occurs in one actual ordinary table host -/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def tableRelativeCoordinates (T : QuasiUniformTable I) (H : SimpleGraph (Label I J))
    (A : NonemptySubset I) : ℝ :=
  Real.log (TemplateGluing.rootSecondMoment H (canonicalDensityHost T H)
    (selectedRootSet A.1 (∅ : Finset J)))

/-- The witness is a member of the encoded ordinary-host sequence, not a
hypothetical graphon or a point merely postulated to be realizable. -/
theorem exists_table_positive_of_relative
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (g : NonemptySubset I → ℝ) {x : NonemptySubset I → ℝ}
    (hx : x ∈ nonemptyRelativeEntropyCone) (hg : 0 < coordinateDot g x) :
    ∃ T : QuasiUniformTable I, 0 < coordinateDot g (tableRelativeCoordinates T H) := by
  change extendNonemptyLinear x ∈ relativeEntropyCone at hx
  obtain ⟨b, hb, h, hh, he⟩ := hx
  obtain ⟨T, L, hpos, _htop, _hd, hq⟩ :=
    almostEntropic_exists_density_host_limits hh b hb H hH hstar
  have hlim : Tendsto (fun n => (L n)⁻¹ • tableRelativeCoordinates (T n) H)
      atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro A
    have hA : (∑ i : A.1, (h {i.1} + b i.1)) - h A.1 = x A := by
      have hxA := congrFun he A.1
      simp only [extendNonemptyLinear_apply, extendNonemptyCoordinates, dif_pos A.2,
        Pi.add_apply, modularMap_apply, totalCorrelationMap_apply] at hxA
      rw [Finset.sum_coe_sort A.1 (fun i : I => h {i} + b i)]
      rw [Finset.sum_add_distrib]
      linarith
    simpa only [tableRelativeCoordinates, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm, hA] using hq A.1 (∅ : Finset J)
  have hdot := (coordinateDot g).continuous.tendsto x |>.comp hlim
  obtain ⟨n, hn⟩ := (hdot.eventually (lt_mem_nhds hg)).exists
  change 0 < coordinateDot g ((L n)⁻¹ • tableRelativeCoordinates (T n) H) at hn
  rw [map_smul, smul_eq_mul] at hn
  exact ⟨T n, (mul_pos_iff_of_pos_left (inv_pos.mpr (hpos n))).mp hn⟩

theorem exists_table_positive_of_invalid
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i)))
    (g : NonemptySubset I → ℝ) (hg : ¬ ValidRelativeInequality g) :
    ∃ T : QuasiUniformTable I, 0 < coordinateDot g (tableRelativeCoordinates T H) := by
  change ¬ ∀ x ∈ nonemptyRelativeEntropyCone, coordinateDot g x ≤ 0 at hg
  push Not at hg
  obtain ⟨x, hx, hpos⟩ := hg
  exact exists_table_positive_of_relative H hH hstar g hx hpos

end

#print axioms exists_table_positive_of_relative
#print axioms exists_table_positive_of_invalid

end TableHost
end EntropyConesInGraphHomomorphismProfiles

