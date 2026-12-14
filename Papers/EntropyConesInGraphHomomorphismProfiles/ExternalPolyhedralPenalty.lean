import Papers.EntropyConesInGraphHomomorphismProfiles.PolyhedralPolarity

/-! # Finite penalties for conditional inequalities on polyhedral cones

The needed case of Kaced--Romashchenko, arXiv:1207.5742v4, Theorem 6.
The proof uses the locally proved closedness of polyhedral linear images and
Mathlib's proved separation theorem. No Farkas or entropy premise is assumed.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I : Type} [Fintype I]

/-- On a polyhedral cone, nonnegativity on the zero set of a nonnegative
functional extends to a single unconditional inequality with a finite penalty. -/
theorem IsPolyhedralCone.exists_nonneg_penalty
    {C : ProperCone ℝ (I → ℝ)} (hC : IsPolyhedralCone (C : Set (I → ℝ)))
    (f g : (I → ℝ) →L[ℝ] ℝ) (hf : ∀ x ∈ C, 0 ≤ f x)
    (hg : ∀ x ∈ C, f x = 0 → 0 ≤ g x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ C, 0 ≤ g x + L * f x := by
  let F : (I → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![f, g]
  let D : ProperCone ℝ (Fin 2 → ℝ) :=
    { carrier := F '' (C : Set (I → ℝ))
      zero_mem' := ⟨0, C.zero_mem, map_zero F⟩
      add_mem' := by
        rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u + v, C.add_mem hu hv, map_add F u v⟩
      smul_mem' := by
        rintro c x ⟨u, hu, rfl⟩
        exact ⟨(c : ℝ) • u, C.smul_mem hu c.property, map_smul F (c : ℝ) u⟩
      isClosed' := (hC.linear_image_pi F).isClosed }
  have hout : ![(0 : ℝ), -1] ∉ D := by
    rintro ⟨x, hx, he⟩
    have hfx : f x = 0 := by simpa [F] using congrFun he 0
    have hgx : g x = -1 := by simpa [F] using congrFun he 1
    have hh := hg x hx hfx
    linarith
  obtain ⟨ell, hnonneg, hnegative⟩ := D.hyperplane_separation_point hout
  let a : ℝ := ell ![1, 0]
  let b : ℝ := ell ![0, 1]
  have hell (z : Fin 2 → ℝ) : ell z = a * z 0 + b * z 1 := by
    have hz : z = z 0 • ![(1 : ℝ), 0] + z 1 • ![(0 : ℝ), 1] := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    change z 0 * a + z 1 * b = _
    ring
  have hb : 0 < b := by
    rw [hell] at hnegative
    simpa using hnegative
  have hbase (x : I → ℝ) (hx : x ∈ C) : 0 ≤ g x + (a / b) * f x := by
    have hh := hnonneg (F x) ⟨x, hx, rfl⟩
    rw [hell] at hh
    change 0 ≤ a * f x + b * g x at hh
    have hdiv := div_nonneg hh hb.le
    have heq : (a * f x + b * g x) / b = g x + (a / b) * f x := by
      field_simp
      ring
    rwa [heq] at hdiv
  refine ⟨max 0 (a / b), le_max_left _ _, ?_⟩
  intro x hx
  have hm := mul_le_mul_of_nonneg_right (le_max_right 0 (a / b)) (hf x hx)
  linarith [hbase x hx]

/-- Two nonnegative zero constraints can be replaced by their sum. In the
entropy application these are the two conditional mutual informations. -/
theorem IsPolyhedralCone.exists_nonneg_penalty_two
    {C : ProperCone ℝ (I → ℝ)} (hC : IsPolyhedralCone (C : Set (I → ℝ)))
    (f₁ f₂ g : (I → ℝ) →L[ℝ] ℝ)
    (hf₁ : ∀ x ∈ C, 0 ≤ f₁ x) (hf₂ : ∀ x ∈ C, 0 ≤ f₂ x)
    (hg : ∀ x ∈ C, f₁ x = 0 → f₂ x = 0 → 0 ≤ g x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ C, 0 ≤ g x + L * (f₁ x + f₂ x) := by
  apply hC.exists_nonneg_penalty (f₁ + f₂) g
  · intro x hx
    exact add_nonneg (hf₁ x hx) (hf₂ x hx)
  · intro x hx hz
    change f₁ x + f₂ x = 0 at hz
    have h₁ := hf₁ x hx
    have h₂ := hf₂ x hx
    exact hg x hx (by linarith) (by linarith)

#print axioms IsPolyhedralCone.exists_nonneg_penalty
#print axioms IsPolyhedralCone.exists_nonneg_penalty_two

end
end EntropyConesInGraphHomomorphismProfiles
