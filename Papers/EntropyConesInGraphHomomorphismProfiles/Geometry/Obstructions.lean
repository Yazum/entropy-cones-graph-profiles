import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Faces
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Projection
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Takahashi

/-! # Corollary 1.2 and the two sets of valid real exponents

The face argument uses substitution only. Elimination enters later for
lifts and for the converse implication from semialgebraicity of the dual.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
noncomputable section

open Applications MvPolynomial

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem pullback (M : J → I → ℚ) {F : Set (J → ℝ)} (h : Semialgebraic F) :
    Semialgebraic (readQ M ⁻¹' F) := by
  obtain ⟨A,hA,P,accept,hP⟩ := h
  let L (j : J) := SignTests.linear (fun i => (M j i : ℝ))
  refine ⟨A,hA,fun a => eval₂ C L (P a),accept,fun x => ?_⟩
  have eq : (eval x).comp (C : ℝ →+* MvPolynomial I ℝ) = RingHom.id _ := by
    ext r
    exact eval_C _
  have ev : (fun j => eval x (L j)) = readQ M x := by
    ext j
    exact SignTests.eval_linear _ _
  simp only [Set.mem_preimage,hP,eval_eval₂,eq,ev,eval₂_id]

theorem exposed_semialgebraic {S F : Set (J → ℝ)}
    (h : IsExposedConeFace S F) (hs : Semialgebraic S) : Semialgebraic F := by
  obtain ⟨L,_,rfl⟩ := h
  obtain ⟨p,hp⟩ := SignTests.represent L
  have hz : Semialgebraic {x | L x = 0} := by
    have he : {x | eval x p = 0} = {x | L x = 0} := by ext x; simp only [Set.mem_setOf_eq,hp]
    rw [← he]
    exact Semialgebraic.zero _
  exact hs.inter hz

theorem transfer {D : Set (I → ℝ)} {S F : Set (J → ℝ)}
    (e : Chart D F) (h : IsExposedConeFace S F) (hs : Semialgebraic S) :
    Semialgebraic D := by
  have hh := pullback e.includeRows (exposed_semialgebraic h hs)
  rwa [substitution e] at hh

theorem both_nonsemialgebraic (external : Takahashi) {k n : ℕ}
    {H : SimpleGraph (Fin n)} {r : (Fin 4 × Fin k) ↪ Fin n} (h : Faces H r) :
    ¬ Semialgebraic (countLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) ∧
    ¬ Semialgebraic (densityLogCone (profileGraph H r) : Set (Slots 4 → ℝ)) :=
  ⟨fun hs => entropy_four external (transfer h.countChart.some h.raw hs),
   fun hs => entropy_four external (transfer h.densityChart.some h.density hs)⟩

structure Obstructions (K : ProperCone ℝ (I → ℝ)) (E : Set (I → ℝ)) : Prop where
  not_polyhedral : ¬ IsPolyhedralCone (K : Set (I → ℝ))
  not_semialgebraic : ¬ Semialgebraic (K : Set (I → ℝ))
  no_auxiliary : ¬ Auxiliary (K : Set (I → ℝ))
  no_semidefinite_lift : ¬ SemidefiniteLift (K : Set (I → ℝ))
  exponents : E = dual (K : Set (I → ℝ))
  exponents_not_semialgebraic : ¬ Semialgebraic E

theorem obstruct {K : ProperCone ℝ (I → ℝ)} {E : Set (I → ℝ)}
    (hp : ¬ IsPolyhedralCone (K : Set (I → ℝ)))
    (hs : ¬ Semialgebraic (K : Set (I → ℝ)))
    (he : E = dual (K : Set (I → ℝ))) : Obstructions K E :=
  ⟨hp,hs,fun h => hs (projection h),fun h => hs (semidefinite_semialgebraic h),
    he,fun h => hs ((polar_iff K).mp (he ▸ h))⟩

/-- The same list in both normalizations, with the zero slice, the
larger face and the two actual multiplicative inequality tests. -/
theorem geometry (external : Takahashi) (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (r : (Fin 4 × Fin k) ↪ Fin n),
      Faces H r ∧ Fintype.card (Slots 4) = 18 ∧
      Obstructions (countLogCone (profileGraph H r)) (countExponents (profileGraph H r)) ∧
      Obstructions (densityLogCone (profileGraph H r)) (densityExponents (profileGraph H r)) := by
  obtain ⟨n,H,r,h⟩ := two_faces 4 k (by decide) hk
  obtain ⟨hp,hq⟩ := nonpolyhedral h
  obtain ⟨hs,ht⟩ := both_nonsemialgebraic external h
  exact ⟨n,H,r,h,h.size,obstruct hp hs (countExponents_eq _),
    obstruct hq ht (densityExponents_eq _)⟩

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
