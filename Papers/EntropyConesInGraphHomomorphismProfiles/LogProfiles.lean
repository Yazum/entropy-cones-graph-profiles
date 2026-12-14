import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteGraphProfiles
import Papers.EntropyConesInGraphHomomorphismProfiles.ConeGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The two logarithmic graph profile cones

Only nonempty finite ordinary simple hosts are used. Every observation must be
strictly positive before its logarithm is admitted as a generator. In particular,
Lean's convention for log zero does not add zero observations to either cone.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
variable (F : ∀ i, SimpleGraph (V i))

def densityLogVector {W : Type*} (G : SimpleGraph W) : I → ℝ :=
  fun i => -Real.log (homDensity (F i) G)

def countLogVector {W : Type*} (G : SimpleGraph W) : I → ℝ :=
  fun i => Real.log (homCount (F i) G : ℝ)

def PositiveProfile {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ i, 0 < homCount (F i) G

theorem positiveProfile_iff_density {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    PositiveProfile F G ↔ ∀ i, 0 < homDensity (F i) G := by
  simp only [PositiveProfile, homCount_pos_iff, homDensity_pos_iff]

omit [∀ i, Fintype (V i)] in
theorem positiveProfile_tensor {W U : Type*} (G : SimpleGraph W) (H : SimpleGraph U)
    (hG : PositiveProfile F G) (hH : PositiveProfile F H) :
    PositiveProfile F (tensorProd G H) := by
  intro i
  rw [homCount_tensor]
  exact Nat.mul_pos (hG i) (hH i)

theorem densityLogVector_nonneg {W : Type*} [Fintype W]
    (G : SimpleGraph W) (i : I) : 0 ≤ densityLogVector F G i := by
  exact neg_nonneg.mpr (Real.log_nonpos (homDensity_nonneg (F i) G)
    (homDensity_le_one (F i) G))

omit [∀ i, Fintype (V i)] in
theorem countLogVector_nonneg {W : Type*} (G : SimpleGraph W)
    (hG : PositiveProfile F G) (i : I) : 0 ≤ countLogVector F G i := by
  apply Real.log_nonneg
  exact_mod_cast hG i

theorem densityLogVector_tensor {W U : Type*} [Fintype W] [Fintype U]
    [Nonempty W] [Nonempty U] (G : SimpleGraph W) (H : SimpleGraph U)
    (hG : PositiveProfile F G) (hH : PositiveProfile F H) :
    densityLogVector F (tensorProd G H) = densityLogVector F G + densityLogVector F H := by
  funext i
  have hGt := ((positiveProfile_iff_density F G).mp hG i).ne'
  have hHt := ((positiveProfile_iff_density F H).mp hH i).ne'
  simp only [densityLogVector, homDensity_tensor, Real.log_mul hGt hHt, Pi.add_apply,
    neg_add_rev]
  exact add_comm _ _

omit [∀ i, Fintype (V i)] in
theorem countLogVector_tensor {W U : Type*} (G : SimpleGraph W) (H : SimpleGraph U)
    (hG : PositiveProfile F G) (hH : PositiveProfile F H) :
    countLogVector F (tensorProd G H) = countLogVector F G + countLogVector F H := by
  funext i
  simp only [countLogVector, homCount_tensor, Nat.cast_mul, Pi.add_apply]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (hG i).ne') (Nat.cast_ne_zero.mpr (hH i).ne')

/-- Every generator comes from one nonempty finite simple unweighted host. -/
def densityLogGenerators : Set (I → ℝ) :=
  {x | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
    PositiveProfile F G ∧ x = densityLogVector F G}

/-- The count cone uses the same admissible hosts and the opposite log sign. -/
def countLogGenerators : Set (I → ℝ) :=
  {x | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : SimpleGraph W),
    PositiveProfile F G ∧ x = countLogVector F G}

theorem densityLogGenerators_add {x y : I → ℝ}
    (hx : x ∈ densityLogGenerators F) (hy : y ∈ densityLogGenerators F) :
    x + y ∈ densityLogGenerators F := by
  obtain ⟨W, _, _, G, hG, rfl⟩ := hx
  obtain ⟨U, _, _, H, hH, rfl⟩ := hy
  exact ⟨W × U, inferInstance, inferInstance, tensorProd G H,
    positiveProfile_tensor F G H hG hH, (densityLogVector_tensor F G H hG hH).symm⟩

omit [∀ i, Fintype (V i)] in
theorem countLogGenerators_add {x y : I → ℝ}
    (hx : x ∈ countLogGenerators F) (hy : y ∈ countLogGenerators F) :
    x + y ∈ countLogGenerators F := by
  obtain ⟨W, _, _, G, hG, rfl⟩ := hx
  obtain ⟨U, _, _, H, hH, rfl⟩ := hy
  exact ⟨W × U, inferInstance, inferInstance, tensorProd G H,
    positiveProfile_tensor F G H hG hH, (countLogVector_tensor F G H hG hH).symm⟩

variable [Fintype I]

def densityLogCone : ProperCone ℝ (I → ℝ) := closedConicHull (densityLogGenerators F)

def countLogCone : ProperCone ℝ (I → ℝ) := closedConicHull (countLogGenerators F)

omit [∀ i, Fintype (V i)] in
theorem densityLogVector_mem_cone {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (hG : PositiveProfile F G) :
    densityLogVector F G ∈ densityLogCone F :=
  subset_closedConicHull _ ⟨W, inferInstance, inferInstance, G, hG, rfl⟩

omit [∀ i, Fintype (V i)] in
theorem countLogVector_mem_cone {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (hG : PositiveProfile F G) :
    countLogVector F G ∈ countLogCone F :=
  subset_closedConicHull _ ⟨W, inferInstance, inferInstance, G, hG, rfl⟩

theorem densityLogCone_nonneg {x : I → ℝ} (hx : x ∈ densityLogCone F) (i : I) :
    0 ≤ x i := by
  apply closedConicHull_nonneg (densityLogGenerators F) (ContinuousLinearMap.proj i) ?_ x hx
  rintro _ ⟨W, _, _, G, _, rfl⟩
  exact densityLogVector_nonneg F G i

omit [∀ i, Fintype (V i)] in
theorem countLogCone_nonneg {x : I → ℝ} (hx : x ∈ countLogCone F) (i : I) :
    0 ≤ x i := by
  apply closedConicHull_nonneg (countLogGenerators F) (ContinuousLinearMap.proj i) ?_ x hx
  rintro _ ⟨W, _, _, G, hG, rfl⟩
  exact countLogVector_nonneg F G hG i

end

#print axioms densityLogVector_tensor
#print axioms countLogVector_tensor
#print axioms densityLogCone_nonneg
#print axioms countLogCone_nonneg

end EntropyConesInGraphHomomorphismProfiles
