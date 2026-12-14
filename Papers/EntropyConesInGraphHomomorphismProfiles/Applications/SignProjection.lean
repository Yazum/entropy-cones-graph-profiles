import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.SignTests

/-! # Encoding a finite Boolean combination by algebraic projections -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section

open MvPolynomial
variable {I A : Type}

theorem Semialgebraic.inter {S T : Set (I → ℝ)} (hs : Semialgebraic S)
    (ht : Semialgebraic T) : Semialgebraic (S ∩ T) := by
  obtain ⟨A,ha,P,p,hp⟩ := hs
  obtain ⟨B,hb,Q,q,hq⟩ := ht
  refine ⟨A ⊕ B,inferInstance,Sum.elim P Q,
    fun r => p (r ∘ Sum.inl) ∧ q (r ∘ Sum.inr),fun x => ?_⟩
  exact and_congr (hp x) (hq x)

theorem Semialgebraic.precomp {S : Set (I → ℝ)} (hs : Semialgebraic S) (f : I → A) :
    Semialgebraic {x : A → ℝ | x ∘ f ∈ S} := by
  obtain ⟨B,hb,P,p,hp⟩ := hs
  exact ⟨B,hb,fun b => rename f (P b),p,fun x => by
    simp only [Set.mem_setOf_eq,hp,eval_rename]⟩

theorem Semialgebraic.positive (p : MvPolynomial I ℝ) :
    Semialgebraic {x | 0 < eval x p} :=
  ⟨Unit,inferInstance,fun _ => p,fun r => r () = true,fun _ => decide_eq_true_iff.symm⟩

theorem Semialgebraic.zero (p : MvPolynomial I ℝ) :
    Semialgebraic {x | eval x p = 0} := by
  refine ⟨Unit,inferInstance,fun _ => p^2,fun r => r () = false,fun x => ?_⟩
  simp only [Set.mem_setOf_eq,map_pow,decide_eq_false_iff_not,not_lt]
  exact ⟨fun h => by simp [h],fun h => sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))⟩

def AlgebraicProjection (T : Set ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (j : J) (p : MvPolynomial J ℝ),
    ∀ t, t ∈ T ↔ ∃ x : J → ℝ, x j = t ∧ eval x p = 0

namespace SignTests

def equations [Fintype A] (P : A → MvPolynomial I ℝ) (s : A → Bool) :
    MvPolynomial (I ⊕ A) ℝ :=
  ∑ a, (condition (s a) (rename Sum.inl (P a)) (X (Sum.inr a))) ^ 2

theorem equations_iff [Fintype A] (P : A → MvPolynomial I ℝ) (s : A → Bool)
    (x : I ⊕ A → ℝ) :
    eval x (equations P s) = 0 ↔
      ∀ a, condition (s a) (eval (x ∘ Sum.inl) (P a)) (x (Sum.inr a)) = 0 := by
  simp only [equations,map_sum,map_pow,sum_sq_zero]
  apply forall_congr'
  intro a
  cases ha : s a <;> simp [condition,eval_rename]

theorem one_pattern [Fintype I] [Fintype A] (j : I) (P : A → MvPolynomial I ℝ) (s : A → Bool) :
    AlgebraicProjection {t | ∃ x : I → ℝ, x j = t ∧
      (fun a => decide (0 < eval x (P a))) = s} := by
  refine ⟨I ⊕ A,inferInstance,Sum.inl j,equations P s,fun t => ?_⟩
  constructor
  · rintro ⟨x,hx,hs⟩
    obtain ⟨z,hz⟩ := (sign_vector (fun a => eval x (P a)) s).mp hs
    exact ⟨Sum.elim x z,hx,(equations_iff P s _).mpr hz⟩
  rintro ⟨x,hx,hs⟩
  exact ⟨x ∘ Sum.inl,hx,(sign_vector (fun a => eval (x ∘ Sum.inl) (P a)) s).mpr
    ⟨x ∘ Sum.inr,(equations_iff P s x).mp hs⟩⟩

end SignTests

theorem Semialgebraic.project [Fintype I] {S : Set (I → ℝ)} (hs : Semialgebraic S)
    (j : I) : ∃ (B : Type) (_ : Fintype B) (T : B → Set ℝ),
      (∀ b, AlgebraicProjection (T b)) ∧ (fun x => x j) '' S = ⋃ b, T b := by
  obtain ⟨A,ha,P,accept,h⟩ := hs
  let B := {s : A → Bool // accept s}
  let signs := fun (x : I → ℝ) a => decide (0 < eval x (P a))
  refine ⟨B,inferInstance,fun s => {t | ∃ x : I → ℝ, x j = t ∧ signs x = s.val},
    fun s => SignTests.one_pattern j P s.val,?_⟩
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨signs x,(h x).mp hx⟩,x,rfl,rfl⟩
  intro ht
  obtain ⟨s,x,hx,he⟩ := Set.mem_iUnion.mp ht
  exact ⟨x,(h x).mpr (show accept (signs x) from he.symm ▸ s.property),hx⟩

end
end EntropyConesInGraphHomomorphismProfiles.Applications
