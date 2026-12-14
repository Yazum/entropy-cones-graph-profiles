import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Auxiliary
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Exponents
import Mathlib.Data.Fintype.Option

/-! # Eliminating any finite real witness block, including the dual-cone test

Auxiliary coordinates need no prescribed ordering. Renaming coordinates,
eliminating one real witness, and iterating suffice. The closing proof
of one-variable elimination is independent of these reductions.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

open Applications

def OneStep : Prop :=
  ∀ (I : Type) (T : Set (I ⊕ Unit → ℝ)), Semialgebraic T →
    Semialgebraic {x : I → ℝ | ∃ z : Unit → ℝ, Sum.elim x z ∈ T}

private theorem eliminate_finite (one : OneStep) (I J : Type) [Finite J] :
    ∀ T : Set (I ⊕ J → ℝ), Semialgebraic T →
      Semialgebraic {x : I → ℝ | ∃ z : J → ℝ, Sum.elim x z ∈ T} := by
  refine Finite.induction_empty_option
    (P := fun K => ∀ T : Set (I ⊕ K → ℝ), Semialgebraic T →
      Semialgebraic {x : I → ℝ | ∃ z : K → ℝ, Sum.elim x z ∈ T}) ?_ ?_ ?_ J
  · intro A B e ih T hT
    let f : I ⊕ B → I ⊕ A := Sum.map id e.symm
    have he : {x : I → ℝ | ∃ z : B → ℝ, Sum.elim x z ∈ T} =
        {x | ∃ z : A → ℝ, (Sum.elim x z) ∘ f ∈ T} := by
      ext x
      constructor
      · rintro ⟨z,hz⟩
        refine ⟨z ∘ e, ?_⟩
        have h : (Sum.elim x (z ∘ e)) ∘ f = Sum.elim x z := by
          funext u
          cases u <;> simp [f]
        rwa [h]
      rintro ⟨z,hz⟩
      refine ⟨z ∘ e.symm, ?_⟩
      have h : (Sum.elim x z) ∘ f = Sum.elim x (z ∘ e.symm) := by
        funext u
        cases u <;> rfl
      rwa [← h]
    rw [he]
    exact ih _ (hT.precomp f)
  · intro T hT
    let f : I ⊕ PEmpty → I := Sum.elim id PEmpty.elim
    have he : {x : I → ℝ | ∃ z : PEmpty → ℝ, Sum.elim x z ∈ T} =
        {x | x ∘ f ∈ T} := by
      ext x
      have eq (z : PEmpty → ℝ) : Sum.elim x z = x ∘ f := by
        funext u
        rcases u with _|u
        · rfl
        exact u.elim
      simp only [Set.mem_setOf_eq, eq]
      exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨PEmpty.elim,h⟩⟩
    rw [he]
    exact hT.precomp f
  intro A _ ih T hT
  let f : I ⊕ Option A → (I ⊕ A) ⊕ Unit :=
    Sum.elim (fun i => Sum.inl (Sum.inl i))
      (fun o => Option.elim o (Sum.inr ()) (fun a => Sum.inl (Sum.inr a)))
  have he : {x : I → ℝ | ∃ z : Option A → ℝ, Sum.elim x z ∈ T} =
      {x | ∃ z : A → ℝ, ∃ u : Unit → ℝ, (Sum.elim (Sum.elim x z) u) ∘ f ∈ T} := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z ∘ some, fun _ => z none, ?_⟩
      have h : (Sum.elim (Sum.elim x (z ∘ some)) (fun _ => z none)) ∘ f =
          Sum.elim x z := by
        funext v
        rcases v with _|(_|_) <;> rfl
      rwa [h]
    rintro ⟨z,u,hu⟩
    let w (o : Option A) := Option.elim o (u ()) z
    refine ⟨w, ?_⟩
    have h : (Sum.elim (Sum.elim x z) u) ∘ f = Sum.elim x w := by
      funext v
      rcases v with _|(_|_) <;> rfl
    rwa [← h]
  rw [he]
  exact ih _ (one (I ⊕ A) _ (hT.precomp f))

/-- Project a finite Boolean combination of real polynomial tests through
an arbitrary finite list of existentially quantified coordinates. -/
theorem Auxiliary.eliminate (one : OneStep) {I : Type} {S : Set (I → ℝ)}
    (h : Auxiliary S) : Semialgebraic S := by
  obtain ⟨J, _, T, ht, he⟩ := h
  rw [show S = {x | ∃ z : J → ℝ, Sum.elim x z ∈ T} from Set.ext he]
  exact eliminate_finite one I J T ht

private theorem semi_compl {I : Type} {S : Set (I → ℝ)} (h : Semialgebraic S) :
    Semialgebraic Sᶜ := by
  obtain ⟨A, ha, p, accept, hp⟩ := h
  exact ⟨A, ha, p, fun b => ¬ accept b, fun x => (hp x).not⟩

open MvPolynomial in
/-- Nonmembership in the nonnegative dual has a single vector witness
with strictly negative pairing. No closedness hypothesis is needed. -/
theorem dual_semialgebraic (one : OneStep) {I : Type} [Fintype I]
    {S : Set (I → ℝ)} (h : Semialgebraic S) : Semialgebraic (dual S) := by
  have ha : Auxiliary (dual S)ᶜ := by
    let f : MvPolynomial (I ⊕ I) ℝ := -∑ i : I, X (Sum.inl i) * X (Sum.inr i)
    refine ⟨I, inferInstance, _, (h.precomp (Sum.inr : I → I ⊕ I)).inter
      (Semialgebraic.positive f), fun x => ?_⟩
    change (¬ ∀ y ∈ S, 0 ≤ ∑ i, x i * y i) ↔
      ∃ z : I → ℝ, Sum.elim x z ∘ Sum.inr ∈ S ∧ 0 < eval (Sum.elim x z) f
    push Not
    simp [f, Function.comp_def]
  simpa only [compl_compl] using semi_compl (ha.eliminate one)

#print axioms Auxiliary.eliminate
#print axioms dual_semialgebraic

end EntropyConesInGraphHomomorphismProfiles.Geometry
