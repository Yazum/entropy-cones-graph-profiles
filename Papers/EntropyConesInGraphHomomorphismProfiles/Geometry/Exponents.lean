import Papers.EntropyConesInGraphHomomorphismProfiles.LogProfiles
import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralPolarity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 6. Real exponents of valid multiplicative inequalities

Use the same positive finite hosts as the two logarithmic profile cones.
The dual here is nonnegative on the cone, unlike the negative polar.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

noncomputable section

variable {I : Type} [Fintype I]

def dual (S : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | ∀ y ∈ S, 0 ≤ ∑ i, x i * y i}

/-- The complement is a projection with one strict polynomial inequality. -/
theorem dual_compl (S : Set (I → ℝ)) :
    (dual S)ᶜ = Prod.fst '' {p : (I → ℝ) × (I → ℝ) |
      p.2 ∈ S ∧ (∑ i, p.1 i * p.2 i) < 0} := by
  ext a
  change (¬ ∀ y ∈ S, 0 ≤ ∑ i, a i * y i) ↔ _
  push Not
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨(a, y), ⟨hy, h⟩, rfl⟩
  rintro ⟨⟨x, y⟩, ⟨hy, h⟩, rfl⟩
  exact ⟨y, hy, h⟩

theorem dual_dual (C : ProperCone ℝ (I → ℝ)) :
    dual (dual (C : Set (I → ℝ))) = (C : Set (I → ℝ)) := by
  ext x
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, hf, hfx⟩ := C.hyperplane_separation_point hn
    have hm : functionalCoordinates f ∈ dual (C : Set (I → ℝ)) := by
      intro y hy
      rw [← coordinateDot_apply, coordinateDot_functionalCoordinates]
      exact hf y hy
    have hv := h _ hm
    rw [← coordinateDot_apply, coordinateDot_comm, coordinateDot_functionalCoordinates] at hv
    exact hfx.not_ge hv
  · intro h a ha
    rw [← coordinateDot_apply, coordinateDot_comm, coordinateDot_apply]
    exact ha x h

theorem dual_closedConicHull (S : Set (I → ℝ)) :
    dual (closedConicHull S : Set (I → ℝ)) = dual S := by
  ext a
  refine ⟨fun h y hy => h y (subset_closedConicHull _ hy), fun h y hy => ?_⟩
  rw [← coordinateDot_apply]
  apply closedConicHull_nonneg S (coordinateDot a) ?_ y hy
  intro z hz
  rw [coordinateDot_apply]
  exact h z hz

private theorem product_eq (s a : I → ℝ) (h : ∀ i, 0 < s i) :
    (∏ i, s i ^ a i) = Real.exp (∑ i, a i * Real.log (s i)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (h i), mul_comm]

variable {V : I → Type} (F : ∀ i, SimpleGraph (V i))

def countExponents : Set (I → ℝ) :=
  {a | ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W),
    PositiveProfile F G → 1 ≤ ∏ i, (homCount (F i) G : ℝ) ^ a i}

def densityExponents : Set (I → ℝ) :=
  {a | ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W),
    PositiveProfile F G → (∏ i, homDensity (F i) G ^ a i) ≤ 1}

theorem countExponents_eq :
    countExponents F = dual (countLogCone F : Set (I → ℝ)) := by
  rw [countLogCone, dual_closedConicHull]
  ext a
  have h (W : Type) (G : SimpleGraph W) (hp : PositiveProfile F G) :
      (1 ≤ ∏ i, (homCount (F i) G : ℝ) ^ a i) ↔ 0 ≤ ∑ i, a i * countLogVector F G i := by
    rw [product_eq (fun i => (homCount (F i) G : ℝ)) a (fun i => Nat.cast_pos.mpr (hp i)),
      Real.one_le_exp_iff]
    rfl
  constructor
  · rintro ha _ ⟨W, _, _, G, hp, rfl⟩
    exact (h W G hp).mp (ha W G hp)
  intro ha W hW hne G hp
  exact (h W G hp).mpr (ha _ ⟨W, hW, hne, G, hp, rfl⟩)

theorem dual_countExponents :
    dual (countExponents F) = (countLogCone F : Set (I → ℝ)) := by
  rw [countExponents_eq, dual_dual]

variable [∀ i, Fintype (V i)]

theorem densityExponents_eq :
    densityExponents F = dual (densityLogCone F : Set (I → ℝ)) := by
  rw [densityLogCone, dual_closedConicHull]
  ext a
  have h (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) (hp : PositiveProfile F G) :
      (∏ i, homDensity (F i) G ^ a i) ≤ 1 ↔ 0 ≤ ∑ i, a i * densityLogVector F G i := by
    rw [product_eq (fun i => homDensity (F i) G) a ((positiveProfile_iff_density F G).mp hp),
      Real.exp_le_one_iff]
    simp only [densityLogVector, mul_neg, Finset.sum_neg_distrib, neg_nonneg]
  constructor
  · rintro ha _ ⟨W, _, _, G, hp, rfl⟩
    exact (h W G hp).mp (ha W G hp)
  intro ha W hW hne G hp
  exact (h W G hp).mpr (ha _ ⟨W, hW, hne, G, hp, rfl⟩)

theorem dual_densityExponents :
    dual (densityExponents F) = (densityLogCone F : Set (I → ℝ)) := by
  rw [densityExponents_eq, dual_dual]

end

#print axioms dual_compl
#print axioms dual_dual
#print axioms dual_closedConicHull
#print axioms countExponents_eq
#print axioms densityExponents_eq
#print axioms dual_countExponents
#print axioms dual_densityExponents

end EntropyConesInGraphHomomorphismProfiles.Geometry
