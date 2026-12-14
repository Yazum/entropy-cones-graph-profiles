import Papers.EntropyConesInGraphHomomorphismProfiles.RootedMomentIsomorphism
import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostLimits
import Papers.EntropyConesInGraphHomomorphismProfiles.TableTemplateLabels

/-! # The original template has exactly the canonical table Q and B coordinates

The set `originalActiveSet a S` is definitionally the compiler's
`singleRootSet a S`. No anchor or source vertex is removed.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I V : Type}

def originalActiveSet (a : I ↪ V) (S : Finset I) : Set V :=
  {v | ∃ i, i ∈ S ∧ a i = v}

theorem originalActiveSet_preimage (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) (S : Finset I) :
    (templateLabels a z hz) ⁻¹' originalActiveSet a S =
      selectedRootSet S (∅ : Finset (OtherVertex a z hz)) := by
  ext v
  change (∃ i, i ∈ S ∧ a i = templateLabels a z hz v) ↔
    ∃ q : RootIndex S (∅ : Finset (OtherVertex a z hz)), selectedRootLabel S ∅ q = v
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨Sum.inl ⟨i, hi⟩, (templateLabels a z hz).injective he⟩
  · rintro ⟨q, hq⟩
    cases q with
    | inl i => exact ⟨i.val, i.property, by rw [← hq]; rfl⟩
    | inr j =>
      exact (Finset.notMem_empty j.val j.property).elim

variable [Fintype I] [Fintype V] (T : QuasiUniformTable I)
variable (H : SimpleGraph V) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)

/-- This is a positive, actual finite Hom type, independently of rigidity. -/
theorem originalCanonical_homCount_pos :
    0 < homCount H (originalDensityHost T (commonTypeSize T) H a z hz) := by
  let q : Choices T (commonTypeSize T / T.rows.card)
      (fun i => commonTypeSize T / Fintype.card (T.alphabet i))
      (fun _ : OtherVertex a z hz => commonTypeSize T) := Classical.arbitrary _
  exact (homCount_pos_iff _ _).mpr ⟨(homOfChoices T _ _ _ (relabeledTemplate H a z hz) q).comp (templateIso H a z hz).symm.toHom⟩

/-- Q in the original single-root template is precisely Q in the canonical host. -/
theorem originalDensity_rootSecondMoment (S : Finset I) :
    TemplateGluing.rootSecondMoment H
      (originalDensityHost T (commonTypeSize T) H a z hz) (originalActiveSet a S) =
    TemplateGluing.rootSecondMoment (relabeledTemplate H a z hz)
      (canonicalDensityHost T (relabeledTemplate H a z hz))
      (selectedRootSet S (∅ : Finset (OtherVertex a z hz))) := by
  letI : Nonempty (Vertex T (commonTypeSize T / T.rows.card)
      (fun i => commonTypeSize T / Fintype.card (T.alphabet i))
      (fun _ : OtherVertex a z hz => commonTypeSize T)) :=
    ⟨Sum.inl (Classical.arbitrary _, Classical.arbitrary _)⟩
  have h := TemplateGluing.rootSecondMoment_sourceIso (relabeledTemplate H a z hz) H
    (originalDensityHost T (commonTypeSize T) H a z hz) (templateIso H a z hz)
    (originalActiveSet a S)
  have hs : (templateIso H a z hz) ⁻¹' originalActiveSet a S =
      selectedRootSet S (∅ : Finset (OtherVertex a z hz)) := originalActiveSet_preimage a z hz S
  rw [hs] at h
  exact h.symm

/-- Every common moment B_j is one on the original vertices, for arbitrary
finite families of root selections, including empty selections. -/
theorem originalDensity_commonMoment (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj z (a i)) {D : Type} [Fintype D] (S : D → Finset I) (j : ℕ) :
    TemplateGluing.rootCommonMoment H (originalDensityHost T (commonTypeSize T) H a z hz)
      (fun i => originalActiveSet a (S i)) j = 1 := by
  have h := TemplateGluing.rootCommonMoment_sourceIso (relabeledTemplate H a z hz) H
    (originalDensityHost T (commonTypeSize T) H a z hz) (templateIso H a z hz)
    (fun i => originalActiveSet a (S i)) j
  have hs (i : D) : (templateIso H a z hz) ⁻¹' originalActiveSet a (S i) =
      selectedRootSet (S i) (∅ : Finset (OtherVertex a z hz)) := originalActiveSet_preimage a z hz (S i)
  simp_rw [hs] at h
  rw [canonicalDensity_commonMoment T _ (relabeledTemplate_rigid H hH a z hz)
    (relabeledTemplate_star H a z hz hstar) S (fun _ => ∅) j] at h
  exact h.symm

#print axioms originalDensity_rootSecondMoment
#print axioms originalDensity_commonMoment

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles




