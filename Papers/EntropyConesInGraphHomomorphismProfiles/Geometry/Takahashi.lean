import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Alphabet
import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.SignProjection

/-! # The four-variable external input in its original coordinates

Use the mathematical convention in `statements/itp-entropy-region.lean`
at open-math-agents revision cf71e1a42eeb86ea579bf51c75cf4d0f4ec81736.
Only the negative answer is a parameter. Conversion of the definitions
of entropy region and semialgebraic set is proved locally.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles.Geometry

noncomputable section

open MvPolynomial Applications

variable {I : Type}

/-- Finite union of pieces given by equations and strict positivity,
allowing the number of tests of either kind to vary with the piece. -/
def BasicUnion (S : Set (I → ℝ)) : Prop :=
  ∃ (n : ℕ) (r s : Fin n → ℕ)
    (eqs : ∀ b, Fin (r b) → MvPolynomial I ℝ)
    (pos : ∀ b, Fin (s b) → MvPolynomial I ℝ),
    S = ⋃ b, {x | (∀ j, eval x (eqs b j) = 0) ∧ ∀ j, 0 < eval x (pos b j)}

/-- The external nonsemialgebraicity assertion for ordinary closure of
the four-variable joint entropy vectors, in bits with the empty slot omitted. -/
def Takahashi : Prop := ¬ BasicUnion (closure (CommonLaws 4))

private theorem from_basic {S : Set (I → ℝ)} (h : BasicUnion S) : Semialgebraic S := by
  obtain ⟨n, r, s, E, P, rfl⟩ := h
  refine ⟨(Σ b, Fin (r b)) ⊕ (Σ b, Fin (s b)), inferInstance,
    Sum.elim (fun j => E j.1 j.2 ^ 2) (fun j => P j.1 j.2),
    fun f => ∃ b, (∀ j, f (.inl ⟨b, j⟩) ≠ true) ∧ ∀ j, f (.inr ⟨b, j⟩) = true,
    fun x => ?_⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Sum.elim_inl, Sum.elim_inr,
    ne_eq, decide_eq_true_eq, map_pow, sq_pos_iff, not_not]

/-- A false strict test splits into two cases, zero and negative.
Pad unused equation and positivity slots by 0 and 1 respectively. -/
private def cell (p : MvPolynomial I ℝ) (positive negative : Bool) :
    MvPolynomial I ℝ × MvPolynomial I ℝ :=
  if positive then (0, p) else if negative then (0, -p) else (p, 1)

private theorem cell_iff (p : MvPolynomial I ℝ) (x : I → ℝ) (b : Bool) :
    decide (0 < eval x p) = b ↔
      ∃ c : Bool, eval x (cell p b c).1 = 0 ∧ 0 < eval x (cell p b c).2 := by
  cases b
  · rw [decide_eq_false_iff_not, not_lt]
    constructor
    · intro h
      rcases h.eq_or_lt with he | hl
      · exact ⟨false, by simp [cell, he]⟩
      · exact ⟨true, by simp [cell, hl]⟩
    rintro ⟨c, he, hp⟩
    cases c
    · exact (show eval x p = 0 by simpa [cell] using he).le
    · exact (show eval x p < 0 by simpa [cell] using hp).le
  · simp [cell]

private theorem to_basic {S : Set (I → ℝ)} (h : Semialgebraic S) : BasicUnion S := by
  obtain ⟨A, hA, P, accept, ht⟩ := h
  let B := {f : A → Bool // accept f} × (A → Bool)
  let C (b : B) (a : A) := cell (P a) (b.1.val a) (b.2 a)
  have hc (x : I → ℝ) :
      x ∈ S ↔ ∃ b : B, (∀ a, eval x (C b a).1 = 0) ∧ ∀ a, 0 < eval x (C b a).2 := by
    let f (a : A) := decide (0 < eval x (P a))
    rw [ht x]
    constructor
    · intro hf
      have hg (a : A) := (cell_iff (P a) x (f a)).mp rfl
      choose g hg using hg
      exact ⟨(⟨f, hf⟩, g), fun a => (hg a).1, fun a => (hg a).2⟩
    rintro ⟨b, hzero, hpos⟩
    have he : f = b.1.val := by
      funext a
      exact (cell_iff _ _ _).mpr ⟨b.2 a, hzero a, hpos a⟩
    change accept f
    rw [he]
    exact b.1.property
  let e := Fintype.equivFin B
  let d := Fintype.equivFin A
  refine ⟨Fintype.card B, fun _ => Fintype.card A, fun _ => Fintype.card A,
    fun i j => (C (e.symm i) (d.symm j)).1,
    fun i j => (C (e.symm i) (d.symm j)).2, ?_⟩
  ext x
  rw [hc x, Set.mem_iUnion]
  apply e.exists_congr'
  intro b
  exact and_congr d.forall_congr_left d.forall_congr_left

theorem basicUnion_iff {S : Set (I → ℝ)} : BasicUnion S ↔ Semialgebraic S :=
  ⟨from_basic, to_basic⟩

theorem entropy_four (external : Takahashi) :
    ¬ Semialgebraic (entropyCone 4 : Set (Subsets 4 → ℝ)) := by
  rw [← common_closure, ← basicUnion_iff]
  exact external

end

#print axioms basicUnion_iff
#print axioms entropy_four

end EntropyConesInGraphHomomorphismProfiles.Geometry
