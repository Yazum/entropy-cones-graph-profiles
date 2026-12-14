import Papers.EntropyConesInGraphHomomorphismProfiles.FinitePolyhedralCover
import Mathlib.Topology.Instances.Rat

/-! # Rational points witnessing strict failure outside a closed cone -/

open Set

namespace EntropyConesInGraphHomomorphismProfiles

variable {J : Type} [Fintype J]

theorem IsPolyhedralCone.convex {P : Set (J → ℝ)} (hP : IsPolyhedralCone P) :
    Convex ℝ P := by
  obtain ⟨I, _, ell, rfl⟩ := hP
  intro x hx y hy a b ha hb _hab i
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

omit [Fintype J] in
theorem denseRange_rationalCoordinates :
    DenseRange (fun q : J → ℚ => fun j => (q j : ℝ)) :=
  DenseRange.piMap (fun _ => Rat.denseRange_cast)

omit [Fintype J] in
theorem exists_rational_interior_outside {P C : Set (J → ℝ)}
    (hP : Convex ℝ P) (hInt : (interior P).Nonempty) (hC : IsClosed C)
    (hout : ¬ P ⊆ C) :
    ∃ q : J → ℚ, (fun j => (q j : ℝ)) ∈ interior P ∧ (fun j => (q j : ℝ)) ∉ C := by
  have hni : ¬ interior P ⊆ C := by
    intro hi
    apply hout
    have hh : closure P ⊆ C := by
      rw [← hP.closure_interior_eq_closure_of_nonempty_interior hInt]
      exact closure_minimal hi hC
    exact subset_closure.trans hh
  obtain ⟨x, hx, hxc⟩ := Set.not_subset.mp hni
  exact denseRange_rationalCoordinates.exists_mem_open
    (isOpen_interior.inter hC.isOpen_compl) ⟨x, hx, hxc⟩

theorem exists_rational_polyhedral_relaxation_failure
    (C : ProperCone ℝ (J → ℝ)) (hInt : (interior (C : Set (J → ℝ))).Nonempty)
    (hNP : ¬ IsPolyhedralCone (C : Set (J → ℝ)))
    (P : (J → Bool) → Set (J → ℝ))
    (hP : ∀ s, IsPolyhedralCone (P s))
    (hContain : ∀ s, (C : Set (J → ℝ)) ∩ coordinateOrthant s ⊆ P s)
    (hOrthant : ∀ s, P s ⊆ coordinateOrthant s) :
    ∃ (s : J → Bool) (q : J → ℚ),
      (fun j => (q j : ℝ)) ∈ P s ∧ (fun j => (q j : ℝ)) ∉ C := by
  obtain ⟨s, hsInt, hsNP⟩ := exists_fullDimensional_nonpolyhedral_orthant C hInt hNP
  have hpInt : (interior (P s)).Nonempty := hsInt.mono (interior_mono (hContain s))
  have hout : ¬ P s ⊆ C := by
    intro hsub
    have he : P s = (C : Set (J → ℝ)) ∩ coordinateOrthant s :=
      subset_antisymm (fun x hx => ⟨hsub hx, hOrthant s hx⟩) (hContain s)
    exact hsNP (he ▸ hP s)
  obtain ⟨q, hq, hqc⟩ := exists_rational_interior_outside (hP s).convex hpInt C.isClosed hout
  exact ⟨s, q, interior_subset hq, hqc⟩

#print axioms exists_rational_polyhedral_relaxation_failure

end EntropyConesInGraphHomomorphismProfiles

