import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalTightHash
import Papers.EntropyConesInGraphHomomorphismProfiles.TableProjectionLaws
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyIdentities

/-! # Entropy of a genuinely hashed quasi-uniform table -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section


variable {Ω Ξ Z : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z]

theorem finiteCollision_pushforward_eq_of_same_fibers (w : Ω → ℝ)
    (X : Ω → Ξ) (Y : Ω → Z) (h : ∀ x y, X x = X y ↔ Y x = Y y) :
    finiteCollision (finitePushforward w X) = finiteCollision (finitePushforward w Y) := by
  simp only [finiteCollision_pushforward, h]

omit [Fintype Ξ] [Fintype Z] in
theorem entropy_lower_of_collision_bound {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hc : finiteCollision w ≤ C * (1 / a + 1 / b)) :
    min (Real.log a) (Real.log b) - Real.log (2 * C) ≤ finiteEntropy w := by
  have hm : 0 < min a b := lt_min ha hb
  have hca := one_div_le_one_div_of_le hm (min_le_left a b)
  have hcb := one_div_le_one_div_of_le hm (min_le_right a b)
  have hc' : finiteCollision w ≤ (2 * C) / min a b := by
    calc
      _ ≤ C * (1 / a + 1 / b) := hc
      _ ≤ C * (1 / min a b + 1 / min a b) :=
        mul_le_mul_of_nonneg_left (add_le_add hca hcb) hC.le
      _ = _ := by ring
  have hl := Real.log_le_log (finiteCollision_pos hw hsum) hc'
  rw [Real.log_div (mul_pos (by norm_num) hC).ne' hm.ne'] at hl
  have hmin : Real.log (min a b) = min (Real.log a) (Real.log b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Real.log_le_log ha h)]
    · rw [min_eq_right h, min_eq_right (Real.log_le_log hb h)]
  rw [hmin] at hl
  linarith [neg_log_finiteCollision_le_entropy hw hsum]

namespace QuasiUniformTable

variable {I : Type} [Fintype I]

/-- The actual uniformly sampled row, before introducing any binning. -/
def rowObservation (T : QuasiUniformTable I) (r : T.rows) (i : I) : T.alphabet i := r.1 i

omit [Fintype I] in
theorem rowObservation_entropy (T : QuasiUniformTable I) (A : Finset I) :
    entropyVector (uniformFiniteWeight T.rows) T.rowObservation A =
      Real.log ((T.projectionSupport A).card : ℝ) := by
  have hh := finiteEntropy_pushforward_eq_of_same_fibers (uniformFiniteWeight T.rows)
    (restrictObservation T.rowObservation A) (T.rowProjection A)
    (fun x y => by
      constructor
      · exact fun h => Subtype.ext h
      · exact fun h => congrArg Subtype.val h)
  rw [T.rowProjection_uniform A, uniformFiniteWeight_entropy, Fintype.card_coe] at hh
  exact hh

omit [Fintype I] in
theorem rowObservation_collision (T : QuasiUniformTable I) (A : Finset I) :
    finiteCollision (finitePushforward (uniformFiniteWeight T.rows) (restrictObservation T.rowObservation A)) =
      1 / ((T.projectionSupport A).card : ℝ) := by
  have hh := finiteCollision_pushforward_eq_of_same_fibers (uniformFiniteWeight T.rows)
    (restrictObservation T.rowObservation A) (T.rowProjection A)
    (fun x y => by
      constructor
      · exact fun h => Subtype.ext h
      · exact fun h => congrArg Subtype.val h)
  rw [T.rowProjection_uniform A] at hh
  rw [hh]
  exact (uniformFiniteWeight_sq_sum (Ω := T.projectionSupport A)).trans (by rw [Fintype.card_coe])

omit [Fintype I] [Fintype Ω] in
theorem restrictObservation_coord_same_fibers {α : I → Type*} {X : Ω → ∀ i, α i}
    (A : Finset I) (i : I) (x y : Ω) :
    (restrictObservation X A x, X x i) = (restrictObservation X A y, X y i) ↔
      restrictObservation X (insert i A) x = restrictObservation X (insert i A) y := by
  constructor
  · intro h
    funext j
    rcases Finset.mem_insert.mp j.2 with hj | hj
    · change X x j.1 = X y j.1
      rw [hj]
      exact congrArg Prod.snd h
    · exact congrFun (congrArg Prod.fst h) ⟨j.1, hj⟩
  · intro h
    apply Prod.ext
    · funext j
      exact congrFun h ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    · exact congrFun h ⟨i, Finset.mem_insert_self i A⟩

omit [Fintype I] in
theorem rowObservation_pair_collision (T : QuasiUniformTable I) (A : Finset I) (i : I) :
    finiteCollision (finitePushforward (uniformFiniteWeight T.rows)
      (fun x => (restrictObservation T.rowObservation A x, T.rowObservation x i))) =
      1 / ((T.projectionSupport (insert i A)).card : ℝ) := by
  rw [finiteCollision_pushforward_eq_of_same_fibers _ _ _
    (restrictObservation_coord_same_fibers A i)]
  exact T.rowObservation_collision (insert i A)

omit [Fintype I] in
theorem rowObservation_pair_entropy (T : QuasiUniformTable I) (A : Finset I) (i : I) :
    finiteEntropy (finitePushforward (uniformFiniteWeight T.rows)
      (fun x => (restrictObservation T.rowObservation A x, T.rowObservation x i))) =
      Real.log ((T.projectionSupport (insert i A)).card : ℝ) := by
  rw [finiteEntropy_pushforward_eq_of_same_fibers _ _ _
    (restrictObservation_coord_same_fibers A i)]
  exact T.rowObservation_entropy (insert i A)

/-- A single actual hash attains the one-coordinate convolution entropy profile
within a constant independent of the table size. -/
theorem exists_hash_entropy_bounds (T : QuasiUniformTable I) (i : I)
    (B : Type) [Fintype B] [Nonempty B] :
    ∃ f : T.alphabet i → B, ∀ A : Finset I,
      let H := finiteEntropy (finitePushforward (uniformFiniteWeight T.rows)
        (fun x => (restrictObservation T.rowObservation A x, f (T.rowObservation x i))))
      let target := min (Real.log ((T.projectionSupport (insert i A)).card : ℝ))
        (Real.log ((T.projectionSupport A).card : ℝ) + Real.log (Fintype.card B : ℝ))
      target - Real.log (2 * (Fintype.card (Finset I) : ℝ)) ≤ H ∧ H ≤ target := by
  have hw : ∀ x : T.rows, 0 ≤ uniformFiniteWeight T.rows x :=
    fun x => (uniformFiniteWeight_pos x).le
  obtain ⟨f, hf⟩ := exists_hash_joint_collision_bound (B := B) hw uniformFiniteWeight_sum
    (fun x : T.rows => T.rowObservation x i)
    (fun A : Finset I => restrictObservation T.rowObservation A)
  refine ⟨f, fun A => ?_⟩
  dsimp only
  have hn (S : Finset I) : 0 < ((T.projectionSupport S).card : ℝ) :=
    Nat.cast_pos.mpr (T.projectionSupport_card_pos S)
  have hm : 0 < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC : 0 < (Fintype.card (Finset I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · have hcol := hf A
    rw [T.rowObservation_pair_collision, T.rowObservation_collision] at hcol
    have hb : 1 / ((T.projectionSupport A).card : ℝ) / (Fintype.card B : ℝ) =
        1 / (((T.projectionSupport A).card : ℝ) * (Fintype.card B : ℝ)) := by ring
    rw [hb] at hcol
    have hh := entropy_lower_of_collision_bound (finitePushforward_nonneg hw _)
      ((sum_finitePushforward _ _).trans uniformFiniteWeight_sum)
      (hn (insert i A)) (mul_pos (hn A) hm) hC hcol
    simpa only [Real.log_mul (hn A).ne' hm.ne'] using hh
  · apply le_min
    · have hh := finiteEntropy_pushforward_le
        (finitePushforward_nonneg hw (fun x => (restrictObservation T.rowObservation A x,
          T.rowObservation x i))) (fun z => (z.1, f z.2))
      rw [finitePushforward_comp, T.rowObservation_pair_entropy] at hh
      exact hh
    · have hh := finiteEntropy_pair_le_sum hw uniformFiniteWeight_sum
        (restrictObservation T.rowObservation A) (fun x => f (T.rowObservation x i))
      have hm' := finiteEntropy_le_log_card (finitePushforward_nonneg hw
        (fun x => f (T.rowObservation x i)))
        ((sum_finitePushforward _ _).trans uniformFiniteWeight_sum)
      change _ ≤ entropyVector (uniformFiniteWeight T.rows) T.rowObservation A + _ at hh
      rw [T.rowObservation_entropy] at hh
      exact hh.trans (add_le_add le_rfl hm')

end QuasiUniformTable

#print axioms entropy_lower_of_collision_bound
#print axioms QuasiUniformTable.exists_hash_entropy_bounds

end
end EntropyConesInGraphHomomorphismProfiles
