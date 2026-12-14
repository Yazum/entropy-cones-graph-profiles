import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.IsolatedForm
import Papers.RealElimination.RealWords
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A uniform bound on coordinate values of solutions

Multiply each short word by the selected coordinate. A word past the cutoff
has a high power factor, which can be reduced in one step. The resulting
linear endomorphism has every possible value of that coordinate as an
eigenvalue, irrespective of the coefficients of the equations.
-/

open RealElimination.RealFormula
namespace EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {L d : ℕ}

abbrev Index (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) := ↥(words I L)

def values (L : ℕ) (x : I → ℝ) : Index I L → ℝ := fun w => word w.val x

theorem values_ne_zero (L : ℕ) (x : I → ℝ) : values L x ≠ 0 := by
  intro he
  have h := congrFun he (⟨[],(words_mem I _ _).mpr (Nat.zero_le _)⟩ : Index I L)
  simp [values,word] at h

theorem Expansion.linear {f : (I → ℝ) → ℝ} (h : Expansion I d f) (hd : d ≤ L) :
    ∃ a : (Index I L → ℝ) →ₗ[ℝ] ℝ, ∀ x, a (values L x) = f x := by
  induction h with
  | atom w =>
    let i : Index I L := ⟨w,(words_mem I L w).mpr hd⟩
    exact ⟨LinearMap.proj i,fun _ => rfl⟩
  | scale c _ ih =>
    obtain ⟨a,ha⟩ := ih hd
    exact ⟨c • a,fun x => by simp [ha]⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih hd
    obtain ⟨b,hb⟩ := jh hd
    exact ⟨a+b,fun x => by simp [ha,hb]⟩
  | mono _ hl ih => exact ih (hl.trans hd)

def cutoff (I : Type) [Fintype I] (d : ℕ) := Fintype.card I * (d+1)

theorem row {g : I → (I → ℝ) → ℝ} (hg : ∀ i, Expansion I d (g i))
    (j : I) (w : Index I (cutoff I d)) :
    ∃ a : (Index I (cutoff I d) → ℝ) →ₗ[ℝ] ℝ,
      ∀ x : I → ℝ, (∀ i, x i ^ (d+1) = g i x) →
        a (values (cutoff I d) x) = x j * word w.val x := by
  let u := j :: w.val
  have hw : w.val.length ≤ cutoff I d := (words_mem I _ _).mp w.property
  have he (x : I → ℝ) : word u x = x j * word w.val x := by simp [word,u]
  by_cases hu : u.length ≤ cutoff I d
  · exact ⟨LinearMap.proj (⟨u,(words_mem I _ _).mpr hu⟩ : Index I (cutoff I d)),
      fun x _ => he x⟩
  obtain ⟨i,v,hv⟩ := long_split I (d+1) u (Nat.lt_of_not_ge hu)
  have hl := hv.length_eq
  rw [List.length_append,List.length_replicate] at hl
  have hlen : u.length = w.val.length+1 := rfl
  obtain ⟨a,ha⟩ := ((hg i).shift v).linear (L := cutoff I d) (by omega)
  refine ⟨a,fun x hx => ?_⟩
  rw [ha,← hx i,mul_comm,← he x]
  simpa [word] using (hv.map x).prod_eq.symm

theorem cardinal {J : Type} [Fintype J] {g : I → (I → ℝ) → ℝ}
    (hg : ∀ i, Expansion I d (g i)) (j : I) (x : J → I → ℝ)
    (hx : ∀ t i, x t i ^ (d+1) = g i (x t))
    (hinj : Function.Injective fun t => x t j) :
    Fintype.card J ≤ Fintype.card (Index I (cutoff I d)) := by
  choose a ha using row hg j
  let A : Module.End ℝ (Index I (cutoff I d) → ℝ) := LinearMap.pi a
  have hv (t : J) : A.HasEigenvector (x t j) (values (cutoff I d) (x t)) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,values_ne_zero _ _⟩
    funext w
    exact ha w (x t) (hx t)
  have h := A.eigenvectors_linearIndependent' _ hinj _ hv
  simpa only [Module.finrank_pi] using h.fintype_card_le_finrank

end
end EntropyConesInGraphHomomorphismProfiles.Applications.Isolated
