import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalTightTable
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyContraction
import Papers.EntropyConesInGraphHomomorphismProfiles.QuasiUniformTables

/-! # The one-coordinate contraction limit in the almost-entropic cone

The auxiliary variable is a deterministic hash of the selected coordinate.
Every finite approximant is its actual conditional entropy vector. There is no
coding theorem or closure-preservation assumption in the input.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} [Fintype I]

/-- One-coordinate principal reduction, proved by actual finite random bins
on the already constructed quasi-uniform approximations. -/
theorem almostEntropic_principal_reduction {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (i : I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδi : δ ≤ h {i}) :
    (fun A => min (h (insert i A)) (h A + δ) - δ) ∈ almostEntropicCone I := by
  obtain ⟨T, L, hL, hLtop, hproj, _⟩ := almostEntropic_exists_table_sequence hh
  let m : ℕ → ℕ := fun n => Nat.ceil (Real.exp (L n * δ))
  have hm (n : ℕ) : 0 < m n := Nat.ceil_pos.mpr (Real.exp_pos _)
  letI (n : ℕ) : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
  have hbins : Tendsto (fun n => Real.log (m n : ℝ) / L n) atTop (𝓝 δ) := by
    have hz : Tendsto (fun n => Real.log ((1 : ℕ) : ℝ) / L n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Nat.cast_one, Real.log_one, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    simpa only [Nat.cast_one, one_mul, zero_add, m] using
      tendsto_log_natCeil_mul_exp_div (m := fun _ => 1) (fun _ => Nat.zero_lt_one)
        hL hLtop hδ hz
  choose f hf using fun n => (T n).exists_hash_entropy_bounds i (Fin (m n))
  let E (n : ℕ) (A : Finset I) : ℝ :=
    finiteEntropy (finitePushforward (uniformFiniteWeight (T n).rows)
      (fun x => (restrictObservation (T n).rowObservation A x,
        f n ((T n).rowObservation x i))))
  let target (n : ℕ) (A : Finset I) : ℝ :=
    min (Real.log (((T n).projectionSupport (insert i A)).card : ℝ))
      (Real.log (((T n).projectionSupport A).card : ℝ) + Real.log (m n : ℝ))
  let C : ℝ := Real.log (2 * (Fintype.card (Finset I) : ℝ))
  have hbound (n : ℕ) (A : Finset I) : target n A - C ≤ E n A ∧ E n A ≤ target n A := by
    simpa only [Fintype.card_fin, E, target, C] using hf n A
  have ht (A : Finset I) : Tendsto (fun n => target n A / L n) atTop
      (𝓝 (min (h (insert i A)) (h A + δ))) := by
    have ht' := (hproj (insert i A)).min ((hproj A).add hbins)
    apply ht'.congr'
    filter_upwards [] with n
    rw [← add_div, min_div_div_right (hL n).le]
  have hC : Tendsto (fun n => C / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hLtop
  have hE (A : Finset I) : Tendsto (fun n => E n A / L n) atTop
      (𝓝 (min (h (insert i A)) (h A + δ))) := by
    have hlow := (ht A).sub hC
    simp only [sub_zero] at hlow
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (ht A)
    · intro n
      simpa only [sub_div] using div_le_div_of_nonneg_right (hbound n A).1 (hL n).le
    · intro n
      exact div_le_div_of_nonneg_right (hbound n A).2 (hL n).le
  have hE0 : Tendsto (fun n => E n ∅ / L n) atTop (𝓝 δ) := by
    simpa only [Finset.insert_empty, almostEntropic_empty hh, zero_add,
      min_eq_right hδi] using hE ∅
  let v (n : ℕ) : Finset I → ℝ := fun A =>
    conditionalEntropyVector (uniformFiniteWeight (T n).rows) (T n).rowObservation
      (fun x => f n ((T n).rowObservation x i)) A / L n
  have hv (n : ℕ) : v n ∈ almostEntropicCone I := by
    have hc := conditionalEntropyVector_mem_almostEntropic
      (fun x : (T n).rows => (uniformFiniteWeight_pos x).le)
      (T n).rowObservation (fun x => f n ((T n).rowObservation x i))
    have hs := almostEntropicCone_smul hc (inv_nonneg.mpr (hL n).le)
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, v] using hs
  have he0 (n : ℕ) : E n ∅ =
      finiteEntropy (finitePushforward (uniformFiniteWeight (T n).rows)
        (fun x => f n ((T n).rowObservation x i))) := by
    apply finiteEntropy_pushforward_eq_of_same_fibers
    intro x y
    simp only [Prod.mk.injEq]
    exact and_iff_right (Subsingleton.elim _ _)
  have hve (n : ℕ) (A : Finset I) : v n A = E n A / L n - E n ∅ / L n := by
    change conditionalEntropy (uniformFiniteWeight (T n).rows)
      (restrictObservation (T n).rowObservation A)
      (fun x => f n ((T n).rowObservation x i)) / L n = _
    rw [conditionalEntropy_eq_sub (fun x => (uniformFiniteWeight_pos x).le), sub_div, he0]
  have hvlim : Tendsto v atTop
      (𝓝 (fun A => min (h (insert i A)) (h A + δ) - δ)) := by
    apply tendsto_pi_nhds.mpr
    intro A
    simpa only [hve] using (hE A).sub hE0
  exact (almostEntropicCone_isClosed I).mem_of_tendsto hvlim (Eventually.of_forall hv)

#print axioms almostEntropic_principal_reduction

end
end EntropyConesInGraphHomomorphismProfiles
