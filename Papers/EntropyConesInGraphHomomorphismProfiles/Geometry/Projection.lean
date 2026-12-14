import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEControl
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Compactify
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Project
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Lifts

/-! # Projection and polarity for real polynomial tests -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
open Applications
noncomputable section

namespace QE

theorem single : OneStep := by
  intro I T h
  obtain ⟨P,hP⟩ := compactify h
  obtain ⟨A,hA⟩ := control P
  let q (i : ↥A × Bool) : MvPolynomial I ℝ := if i.2 then i.1.val else -i.1.val
  let sig (x : I → ℝ) := fun i => decide (0 < MvPolynomial.eval x (q i))
  refine ⟨↥A × Bool,inferInstance,q,fun b =>
    ∃ y : I → ℝ, sig y = b ∧ ∃ z : Unit → ℝ, Sum.elim y z ∈ T,fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨x,rfl,hx⟩
  rintro ⟨y,he,hy⟩
  apply hP y x _ hy
  apply hA
  intro a ha
  have hp := decide_eq_decide.mp (congrFun he (⟨a,ha⟩,true))
  have hn := decide_eq_decide.mp (congrFun he (⟨a,ha⟩,false))
  simp only [q,if_true,Bool.false_eq_true,if_false,map_neg,Left.neg_pos_iff] at hp hn
  exact ⟨by grind,hp⟩

end QE

variable {I : Type} {S : Set (I → ℝ)}

theorem projection (h : Auxiliary S) : Semialgebraic S :=
  h.eliminate QE.single

theorem semidefinite_semialgebraic [Fintype I] (h : SemidefiniteLift S) :
    Semialgebraic S := projection h.auxiliary

theorem polar [Fintype I] (h : Semialgebraic S) : Semialgebraic (dual S) :=
  dual_semialgebraic QE.single h

theorem polar_iff [Fintype I] (C : ProperCone ℝ (I → ℝ)) :
    Semialgebraic (dual (C : Set (I → ℝ))) ↔ Semialgebraic (C : Set (I → ℝ)) := by
  refine ⟨fun h => ?_,polar⟩
  have hh := polar h
  rwa [dual_dual] at hh

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
