import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalCopyEntropy
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyCoordinates

/-!
# The five-variable copy lemma from actual finite probability weights

Coordinates 0,1,2,3 are preserved and coordinate 4 copies coordinate 0 given
coordinates 1 and 2. Tagged alphabets only express different original finite
alphabets in a common finite type; their observation fibers are unchanged.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

variable {Ω : Type} [Fintype Ω] {α : Fin 4 → Type} [∀ i, Fintype (α i)]

def fiveCopyCondition (X : Ω → ∀ i, α i) (x : Ω) : α 1 × α 2 := (X x 1, X x 2)

def fiveCopyObservation (X : Ω → ∀ i, α i) (q : Ω × Ω) :
    Fin 5 → (Σ i : Fin 4, α i) :=
  ![⟨0, X q.1 0⟩, ⟨1, X q.1 1⟩, ⟨2, X q.1 2⟩, ⟨3, X q.1 3⟩, ⟨0, X q.2 0⟩]

omit [Fintype Ω] [∀ i, Fintype (α i)] in
@[simp] theorem fiveCopyObservation_castSucc (X : Ω → ∀ i, α i)
    (q : Ω × Ω) (i : Fin 4) : fiveCopyObservation X q i.castSucc = ⟨i, X q.1 i⟩ := by
  fin_cases i <;> rfl

def fiveCopyEntropy (w : Ω → ℝ) (X : Ω → ∀ i, α i) : Finset (Fin 5) → ℝ :=
  entropyVector (conditionalCopyWeight w (fiveCopyCondition X)) (fiveCopyObservation X)

/-- Every subset of the original four variables retains exactly its entropy. -/
theorem fiveCopyEntropy_original {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) (A : Finset (Fin 4)) :
    fiveCopyEntropy w X (A.image Fin.castSucc) = entropyVector w X A := by
  calc
    _ = finiteEntropy (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => restrictObservation X A q.1)) := by
      unfold fiveCopyEntropy entropyVector marginalWeight
      apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
      intro q q'
      constructor
      · intro h
        funext i
        have hi := congrFun h ⟨i.val.castSucc, Finset.mem_image_of_mem _ i.property⟩
        simp only [restrictObservation, fiveCopyObservation_castSucc] at hi
        exact eq_of_heq (Sigma.mk.inj_iff.mp hi).2
      · intro h
        funext j
        obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
        change fiveCopyObservation X q j.val = fiveCopyObservation X q' j.val
        rw [← hij, fiveCopyObservation_castSucc, fiveCopyObservation_castSucc]
        exact congrArg (Sigma.mk i) (congrFun h ⟨i, hi⟩)
    _ = finiteEntropy (finitePushforward w (restrictObservation X A)) :=
      congrArg finiteEntropy
        (finitePushforward_conditionalCopyWeight_left hw (fiveCopyCondition X)
          (restrictObservation X A))
    _ = _ := by
      unfold entropyVector marginalWeight
      exact congrArg (fun F : Fintype (∀ i : A, α i.val) =>
        @finiteEntropy _ F (finitePushforward w (restrictObservation X A)))
        (Subsingleton.elim _ _)

private theorem entropy_single_four (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {4} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X)) (fun q => X q.2 0)) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation]

private theorem entropy_single_zero (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X)) (fun q => X q.1 0)) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation]

private theorem entropy_first_four (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {1, 4} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.2 0, X q.1 1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation, and_comm]

private theorem entropy_zero_first (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0, 1} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.1 0, X q.1 1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation]

private theorem entropy_second_four (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {2, 4} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.2 0, X q.1 2))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation, and_comm]

private theorem entropy_zero_second (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0, 2} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.1 0, X q.1 2))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation]

private theorem entropy_joint_four (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {1, 2, 4} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.2 0, fiveCopyCondition X q.1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation,
    fiveCopyCondition, and_comm, and_left_comm]

private theorem entropy_zero_joint (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0, 1, 2} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (X q.1 0, fiveCopyCondition X q.1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation,
    fiveCopyCondition]

private theorem entropy_all_original (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0, 1, 2, 3} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => ((X q.1 0, X q.1 3), fiveCopyCondition X q.1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation,
    fiveCopyCondition, and_comm, and_left_comm, and_assoc]

private theorem entropy_condition (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {1, 2} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => fiveCopyCondition X q.1)) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation,
    fiveCopyCondition]

private theorem entropy_all_five (w : Ω → ℝ) (X : Ω → ∀ i, α i) :
    fiveCopyEntropy w X {0, 1, 2, 3, 4} = finiteEntropy
      (finitePushforward (conditionalCopyWeight w (fiveCopyCondition X))
        (fun q => (((X q.1 0, X q.1 3), X q.2 0), fiveCopyCondition X q.1))) := by
  unfold fiveCopyEntropy entropyVector marginalWeight
  apply (config := { synthAssignedInstances := false }) finiteEntropy_pushforward_eq_of_same_fibers
  intro q q'
  simp [restrictObservation, funext_iff, Subtype.forall, fiveCopyObservation,
    fiveCopyCondition, and_comm, and_left_comm, and_assoc]

theorem fiveCopyEntropy_constraints {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → ∀ i, α i) : CopyConstraints (fiveCopyEntropy w X) := by
  constructor
  · rw [entropy_single_four, entropy_single_zero,
      finitePushforward_conditionalCopyWeight_right hw _ (fun x => X x 0),
      finitePushforward_conditionalCopyWeight_left hw _ (fun x => X x 0)]
  · rw [entropy_first_four, entropy_zero_first]
    have hc := finitePushforward_conditionalCopyWeight_copy_partial hw
      (fiveCopyCondition X) (fun x => X x 0) Prod.fst
    change finitePushforward _ (fun (q : Ω × Ω) => (X q.2 0, X q.1 1)) = _ at hc
    rw [hc, finitePushforward_conditionalCopyWeight_left hw _ (fun x => (X x 0, X x 1))]
    rfl
  · rw [entropy_second_four, entropy_zero_second]
    have hc := finitePushforward_conditionalCopyWeight_copy_partial hw
      (fiveCopyCondition X) (fun x => X x 0) Prod.snd
    change finitePushforward _ (fun (q : Ω × Ω) => (X q.2 0, X q.1 2)) = _ at hc
    rw [hc, finitePushforward_conditionalCopyWeight_left hw _ (fun x => (X x 0, X x 2))]
    rfl
  · rw [entropy_joint_four, entropy_zero_joint,
      finitePushforward_conditionalCopyWeight_copy_joint hw _ (fun x => X x 0),
      finitePushforward_conditionalCopyWeight_left hw _ (fun x => (X x 0, fiveCopyCondition X x))]
  · have hc := conditionalCopyWeight_entropy_identity hw (fiveCopyCondition X)
      (fun x => (X x 0, X x 3)) (fun x => X x 0)
    rw [← entropy_all_original, ← entropy_joint_four, ← entropy_condition,
      ← entropy_all_five] at hc
    norm_num [cmi, Finset.union_insert, Finset.union_singleton, Finset.insert_comm] at hc ⊢
    linarith

/-- The finite copy lemma, with the entire original four-variable entropy
vector preserved. All five variables come from one explicit finite law. -/
theorem entropic_exists_copy {h : Finset (Fin 4) → ℝ} (hh : h ∈ EntropicVectors (Fin 4)) :
    ∃ g : Finset (Fin 5) → ℝ, g ∈ EntropicVectors (Fin 5) ∧
      (∀ S : Finset (Fin 4), g (S.image Fin.castSucc) = h S) ∧ CopyConstraints g := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  refine ⟨fiveCopyEntropy w X, ?_, fiveCopyEntropy_original hw X,
    fiveCopyEntropy_constraints hw X⟩
  apply entropyVector_mem_entropic _ (conditionalCopyWeight_nonneg hw _)
    _ (fiveCopyObservation X)
  simpa only [sum_conditionalCopyWeight hw] using hwsum

#print axioms fiveCopyEntropy_constraints
#print axioms entropic_exists_copy

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
