import Papers.EntropyConesInGraphHomomorphismProfiles.ConeLimitBoxes
import Papers.EntropyConesInGraphHomomorphismProfiles.ConeGeometry
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Passing simultaneous coordinate bounds to a closed conic hull

Finite-dimensional closedness is proved with bounded witnesses. This prevents
an unjustified interchange of closure and projection in the entropy-face proof.
-/

open scoped Topology
open Filter Set

namespace EntropyConesInGraphHomomorphismProfiles

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

theorem isClosed_boxWitness {C : Set (J → ℝ)} (hC : IsClosed C)
    (l u : E →L[ℝ] (J → ℝ)) :
    IsClosed {x : E | ∃ d ∈ C, ∀ j, l x j ≤ d j ∧ d j ≤ u x j} := by
  apply IsSeqClosed.isClosed
  intro f x hf hx
  choose d hd hb using hf
  have hl := (l.continuous.tendsto x).comp hx
  have hu := (u.continuous.tendsto x).comp hx
  obtain ⟨L, hL⟩ := hl.cauchySeq.isBounded_range.exists_norm_le
  obtain ⟨U, hU⟩ := hu.cauchySeq.isBounded_range.exists_norm_le
  have hcompact : IsCompact (Icc (fun _ : J => -L) (fun _ : J => U)) := isCompact_Icc
  have hmem (n : ℕ) : d n ∈ Icc (fun _ : J => -L) (fun _ : J => U) := by
    constructor <;> intro j
    · have hnorm := hL (l (f n)) (mem_range_self n)
      have hpi := norm_le_pi_norm (l (f n)) j
      rw [Real.norm_eq_abs] at hpi
      have hlo := neg_abs_le (l (f n) j)
      exact (by linarith : -L ≤ l (f n) j).trans (hb n j).1
    · have hnorm := hU (u (f n)) (mem_range_self n)
      have hpi := norm_le_pi_norm (u (f n)) j
      rw [Real.norm_eq_abs] at hpi
      have hup := le_abs_self (u (f n) j)
      exact (hb n j).2.trans (by linarith : u (f n) j ≤ U)
  obtain ⟨z, _, φ, hφ, hz⟩ := hcompact.tendsto_subseq hmem
  refine ⟨z, hC.mem_of_tendsto hz (Eventually.of_forall fun n => hd (φ n)), fun j => ?_⟩
  have hj := (continuous_apply j).tendsto z |>.comp hz
  have hlj := ((continuous_apply j).tendsto (l x)).comp (hl.comp hφ.tendsto_atTop)
  have huj := ((continuous_apply j).tendsto (u x)).comp (hu.comp hφ.tendsto_atTop)
  exact ⟨le_of_tendsto_of_tendsto' hlj hj (fun n => (hb (φ n) j).1),
    le_of_tendsto_of_tendsto' hj huj (fun n => (hb (φ n) j).2)⟩

/-- A closed cone of points admitting one simultaneous bounded cone witness. -/
def boxWitnessCone (C : ProperCone ℝ (J → ℝ)) (l u : E →L[ℝ] (J → ℝ)) :
    ProperCone ℝ E where
  carrier := {x | ∃ d ∈ C, ∀ j, l x j ≤ d j ∧ d j ≤ u x j}
  zero_mem' := by
    refine ⟨0, C.zero_mem, fun j => ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨d, hd, hb⟩ ⟨e, he, hc⟩
    refine ⟨d + e, C.add_mem hd he, fun j => ?_⟩
    simpa only [map_add, Pi.add_apply] using
      And.intro (add_le_add (hb j).1 (hc j).1) (add_le_add (hb j).2 (hc j).2)
  smul_mem' := by
    rintro a x ⟨d, hd, hb⟩
    refine ⟨(a : ℝ) • d, C.smul_mem hd a.2, fun j => ?_⟩
    change l ((a : ℝ) • x) j ≤ ((a : ℝ) • d) j ∧
      ((a : ℝ) • d) j ≤ u ((a : ℝ) • x) j
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using
      And.intro (mul_le_mul_of_nonneg_left (hb j).1 a.2)
        (mul_le_mul_of_nonneg_left (hb j).2 a.2)
  isClosed' := isClosed_boxWitness C.isClosed l u

theorem closedConicHull_boxWitness (S : Set E) (C : ProperCone ℝ (J → ℝ))
    (l u : E →L[ℝ] (J → ℝ))
    (hS : ∀ x ∈ S, ∃ d ∈ C, ∀ j, l x j ≤ d j ∧ d j ≤ u x j) :
    ∀ x ∈ closedConicHull S, ∃ d ∈ C, ∀ j, l x j ≤ d j ∧ d j ≤ u x j := by
  exact closedConicHull_minimal S (boxWitnessCone C l u) hS

theorem closedConicHull_zeroError (S : Set E) (C : ProperCone ℝ (J → ℝ))
    (q : E →L[ℝ] (J → ℝ)) (a b : E →L[ℝ] ℝ)
    (hS : ∀ x ∈ S, ∃ d ∈ C, ∀ j, q x j - a x ≤ d j ∧ d j ≤ q x j + b x)
    {x : E} (hx : x ∈ closedConicHull S) (ha : a x = 0) (hb : b x = 0) :
    q x ∈ C := by
  let c : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  obtain ⟨d, hd, hdq⟩ := closedConicHull_boxWitness S C (q - c.comp a) (q + c.comp b) hS x hx
  have he : d = q x := by
    funext j
    have hh := hdq j
    change q x j - a x ≤ d j ∧ d j ≤ q x j + b x at hh
    rw [ha, hb, sub_zero, add_zero] at hh
    exact le_antisymm hh.2 hh.1
  rwa [← he]

#print axioms isClosed_boxWitness
#print axioms closedConicHull_zeroError

end EntropyConesInGraphHomomorphismProfiles

