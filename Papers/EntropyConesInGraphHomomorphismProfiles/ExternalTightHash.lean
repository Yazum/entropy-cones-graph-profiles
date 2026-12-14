import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalTightCollision
import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalEntropyInequalities

/-! # One common hash controls every member of a finite observation family -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := 100000) tightHashDecEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {F J : Type*} [Fintype F] [Nonempty F] [Fintype J]

/-- A deterministic choice from finite averaging, with a single common choice
for the whole family. The cost is only its cardinality. -/
theorem exists_simultaneous_uniform_bound (Q : F → J → ℝ) (c : J → ℝ)
    (hQ : ∀ f j, 0 ≤ Q f j) (hc : ∀ j, 0 < c j)
    (hmean : ∀ j, finiteExpectation (uniformFiniteWeight F) (fun f => Q f j) ≤ c j) :
    ∃ f, ∀ j, Q f j ≤ (Fintype.card J : ℝ) * c j := by
  let R : F → ℝ := fun f => ∑ j, Q f j / c j
  have hR : finiteExpectation (uniformFiniteWeight F) R ≤ (Fintype.card J : ℝ) := by
    rw [show R = (fun f => ∑ j, Q f j / c j) from rfl, finiteExpectation_sum]
    calc
      _ ≤ ∑ _j : J, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have he : finiteExpectation (uniformFiniteWeight F) (fun f => Q f j / c j) =
            finiteExpectation (uniformFiniteWeight F) (fun f => Q f j) / c j := by
          simp only [finiteExpectation, mul_div_assoc, Finset.sum_div]
        rw [he]
        exact (div_le_one (hc j)).mpr (hmean j)
      _ = _ := by simp
  have hR' : (∑ f, uniformFiniteWeight F f * R f) ≤
      ∑ f, uniformFiniteWeight F f * (Fintype.card J : ℝ) := by
    change finiteExpectation (uniformFiniteWeight F) R ≤
      finiteExpectation (uniformFiniteWeight F) (fun _ => (Fintype.card J : ℝ))
    simpa only [finiteExpectation_const _ uniformFiniteWeight_sum] using hR
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hR'
  have hf' : R f ≤ (Fintype.card J : ℝ) :=
    (mul_le_mul_iff_right₀ (uniformFiniteWeight_pos f)).mp hf
  refine ⟨f, fun j => ?_⟩
  have hj : Q f j / c j ≤ R f :=
    Finset.single_le_sum (fun k _ => div_nonneg (hQ f k) (hc k).le) (Finset.mem_univ j)
  exact (div_le_iff₀ (hc j)).mp (hj.trans hf')

variable {Ω Ξ B : Type*} [Fintype Ω] [Fintype Ξ] [Fintype B] [Nonempty B]
variable {Z : J → Type*} [∀ j, Fintype (Z j)]

omit [Fintype F] [Nonempty F] in
/-- A single hash gives all the needed collision bounds at once. -/
theorem exists_hash_joint_collision_bound {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (X : Ω → Ξ) (Y : ∀ j, Ω → Z j) :
    ∃ f : Ξ → B, ∀ j,
      finiteCollision (finitePushforward w (fun x => (Y j x, f (X x)))) ≤
        (Fintype.card J : ℝ) *
          (finiteCollision (finitePushforward w (fun x => (Y j x, X x))) +
            finiteCollision (finitePushforward w (Y j)) / (Fintype.card B : ℝ)) := by
  apply exists_simultaneous_uniform_bound
  · intro f j
    exact finiteCollision_nonneg _
  · intro j
    exact add_pos_of_pos_of_nonneg
      (finiteCollision_pos (finitePushforward_nonneg hw _) ((sum_finitePushforward _ _).trans hsum))
      (div_nonneg (finiteCollision_nonneg _) (Nat.cast_nonneg _))
  · intro j
    exact average_hash_joint_collision_le w X (Y j)

#print axioms exists_simultaneous_uniform_bound
#print axioms exists_hash_joint_collision_bound

end
end EntropyConesInGraphHomomorphismProfiles
