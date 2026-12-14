import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalCopyFiniteExtension
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyConditional
import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyClosedCoordinates

/-!
# Proved Matúš inequalities and conditional Ingleton on the almost-entropic cone

The infinite family is obtained by induction from an actual finite conditional
copy law.  The passage to the almost-entropic cone uses continuity of each fixed
linear inequality; the subsequent scalar limit is taken at a fixed cone point.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

private theorem entropic_shannon_decidable {I : Type} [DecidableEq I]
    {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I) : Shannon h := by
  exact (congrArg (fun d : DecidableEq I => @Shannon I d h)
    (Subsingleton.elim _ _)).mp (entropic_shannon hh)

private theorem entropic_regroup_decidable {I J : Type} [DecidableEq I]
    {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I) (S : J → Finset I) :
    (fun A => h (A.biUnion S)) ∈ EntropicVectors J := by
  exact (congrArg (fun d : DecidableEq I =>
    (fun A => h (@Finset.biUnion J I d A S)) ∈ EntropicVectors J)
    (Subsingleton.elim _ _)).mp (entropic_regroup hh S)

private def copyRegroup : Fin 4 → Finset (Fin 5) :=
  ![{0, 4}, {1, 4}, {2, 4}, {3}]

/-- The first Matúš family for every exact finite entropy vector, proved from
Shannon inequalities by repeated finite conditional copying. -/
theorem entropic_matus (s : ℕ) :
    ∀ h ∈ EntropicVectors (Fin 4), 0 ≤ matusDefect s h {0} {1} {2} {3} := by
  induction s with
  | zero =>
      intro h hh
      simpa [matusDefect] using entropic_shannon_decidable hh {1} {2} {0}
  | succ s ih =>
      intro h hh
      obtain ⟨g, hg, hres, hc⟩ := entropic_exists_copy hh
      have hgroup := ih (fun T => g (T.biUnion copyRegroup))
        (entropic_regroup_decidable hg copyRegroup)
      rw [matusDefect_biUnion] at hgroup
      have hprev : 0 ≤ matusDefect s g {0, 4} {1, 4} {2, 4} {3} := by
        simpa [copyRegroup] using hgroup
      have hnext := matusDefect_copy_step s g (entropic_shannon_decidable hg) hc hprev
      have heq := matusDefect_image (s + 1) g Fin.castSucc {0} {1} {2} {3}
      have hrestrict : (fun T => g (T.image Fin.castSucc)) = h := funext hres
      rw [hrestrict] at heq
      rw [heq]
      simpa only [Finset.image_singleton] using hnext

/-- The family also applies to arbitrary overlapping groups of coordinates. -/
theorem entropic_matus_groups {I : Type} [DecidableEq I] {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) (s : ℕ) (A B C D : Finset I) :
    0 ≤ matusDefect s h A B C D := by
  let S : Fin 4 → Finset I := ![A, B, C, D]
  have hg := entropic_matus s _ (entropic_regroup_decidable hh S)
  rw [matusDefect_biUnion] at hg
  simpa [S] using hg

/-- Each fixed member of the family is valid on the entire almost-entropic
cone, with no alphabet or support restriction. -/
theorem almostEntropic_matus {I : Type} [DecidableEq I] {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (s : ℕ) (A B C D : Finset I) :
    0 ≤ matusDefect s h A B C D := by
  apply nonneg_on_almostEntropic (F := fun g => matusDefect s g A B C D) ?_ ?_ hh
  · unfold matusDefect mi cmi
    fun_prop
  · intro g hg
    exact entropic_matus_groups hg s A B C D

/-- The conditional Ingleton inequality (I5') used in the nonpolyhedrality
argument.  It is proved on the closed cone, not just on exact entropy vectors. -/
theorem almostEntropic_conditional_ingleton {I : Type} [DecidableEq I]
    {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (A B C D : Finset I)
    (hBC_D : cmi h B C D = 0) (hCD_B : cmi h C D B = 0) :
    0 ≤ ingleton h A B C D :=
  conditional_ingleton_of_matus h A B C D
    (fun s => almostEntropic_matus hh s C D B A) hBC_D hCD_B

/-- A decidable-instance independent form convenient for concrete finite
coordinate types in the final nonpolyhedrality argument. -/
theorem almostEntropic_cmi_nonneg {I : Type} [DecidableEq I]
    {h : Finset I → ℝ} (hh : h ∈ almostEntropicCone I) (A B C : Finset I) :
    0 ≤ cmi h A B C := by
  exact (congrArg (fun d : DecidableEq I => 0 ≤ @cmi I d h A B C)
    (Subsingleton.elim _ _)).mp (almostEntropic_shannon hh A B C)

#print axioms entropic_matus
#print axioms almostEntropic_matus
#print axioms almostEntropic_conditional_ingleton

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
