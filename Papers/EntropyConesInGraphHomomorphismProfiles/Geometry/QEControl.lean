import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QESweep
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEPartition
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.Remainder
import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEDegree

/-! # A finite list of coefficient tests controls all attainable sign patterns

Remove a polynomial p of highest degree. On each root of a remaining
polynomial q use the pseudo-remainder of p for the actual degree of q.
Between roots use monotonicity on the derivative cells. This construction
also treats a specialization to the zero polynomial.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section
open Polynomial Set

variable {I : Type}

def Tests (A : Finset (MvPolynomial I ℝ)) (x y : I → ℝ) : Prop :=
  ∀ a ∈ A, Same (MvPolynomial.eval x a) (MvPolynomial.eval y a)

def Control (P : Finset (Param I)) : Prop :=
  ∃ A : Finset (MvPolynomial I ℝ), ∀ x y, Tests A x y →
    ∀ s ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (-1 : ℝ) 1, Agree P x y s t

def endTests (P : Finset (Param I)) (a : ℝ) : Finset (MvPolynomial I ℝ) :=
  P.image fun p => p.eval (MvPolynomial.C a)

theorem eval_specialize (x : I → ℝ) (a : ℝ) (p : Param I) :
    (spec x p).eval a = MvPolynomial.eval x (p.eval (MvPolynomial.C a)) := by
  simp only [spec,eval_map,← eval₂_at_apply, MvPolynomial.eval_C]

theorem endpoint {P : Finset (Param I)} {x y : I → ℝ} {a : ℝ}
    (h : Tests (endTests P a) x y) : Agree P x y a a := by
  intro p hp
  rw [eval_specialize,eval_specialize]
  exact h _ (Finset.mem_image_of_mem _ hp)

def coeffTests (P : Finset (Param I)) : Finset (MvPolynomial I ℝ) :=
  P.biUnion fun p => p.support.image p.coeff

theorem spec_degree {P : Finset (Param I)} {x y : I → ℝ}
    (h : Tests (coeffTests P) x y) {q : Param I} (hq : q ∈ P) :
    (spec x q).natDegree = (spec y q).natDegree := by
  have e (n : ℕ) : (spec x q).coeff n = 0 ↔ (spec y q).coeff n = 0 := by
    simp only [spec, coeff_map]
    by_cases hn : n ∈ q.support
    · exact (h _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image_of_mem _ hn⟩)).1
    · simp [notMem_support_iff.mp hn]
  exact le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (e n).mpr (coeff_eq_zero_of_natDegree_lt hn))
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (e n).mp (coeff_eq_zero_of_natDegree_lt hn))

theorem root_degree {q : Polynomial ℝ} {s : ℝ} (hq : q ≠ 0) (hs : q.eval s = 0) :
    0 < q.natDegree := by
  by_contra! h
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [e,eval_C] at hs
  exact hq (e.trans (by rw [hs,map_zero]))

theorem root_tests (p : Param I) (Q : Finset (Param I))
    (hq : ∀ q ∈ Q, q.natDegree ≤ p.natDegree) :
    ∃ R : Finset (Param I), (∀ r ∈ R, r.natDegree < p.natDegree) ∧
      ∀ (x y : I → ℝ) (s t : ℝ), Tests (coeffTests Q) x y → Agree (Q ∪ R) x y s t →
        (∃ q ∈ Q, spec x q ≠ 0 ∧ (spec x q).eval s = 0) →
        Same ((spec x p).eval s) ((spec y p).eval t) := by
  choose r hr he using fun j : (↥Q × Fin p.natDegree) =>
    remainder p j.1.val (j.2.val+1) (Nat.succ_pos _)
  refine ⟨Finset.univ.image r,?_,?_⟩
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (hr j).trans_le j.2.isLt
  rintro x y s t hdeg hsame ⟨q,hmem,hne,hroot⟩
  have hpos := root_degree hne hroot
  have hle : (spec x q).natDegree ≤ p.natDegree :=
    le_trans natDegree_map_le (hq q hmem)
  let j : ↥Q × Fin p.natDegree := (⟨q,hmem⟩,⟨(spec x q).natDegree - 1,by omega⟩)
  have hj : (spec x q).natDegree = j.2.val+1 := (Nat.sub_add_cancel hpos).symm
  have hy := (hsame _ (Finset.mem_union_left _ hmem)).1.mp hroot
  have e := hsame _ (Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ j)))
  exact (he j x s hj hroot).trans (e.trans (he j y t
    ((spec_degree hdeg hmem).symm.trans hj) hy).symm)

theorem control (P : Finset (Param I)) : Control P := by
  refine degree_induction Control ?_ ?_ P
  · intro P hP
    refine ⟨endTests P 0,fun x y h s hs => ⟨s,hs,?_⟩⟩
    intro p hp
    have e := endpoint h p hp
    rw [eq_C_of_natDegree_eq_zero (hP p hp)] at e ⊢
    simpa only [spec,Polynomial.map_C,eval_C] using e
  intro P p _ _ Q hD hdp hrest hq ih
  obtain ⟨R,hR,hroot⟩ := root_tests p Q hq
  obtain ⟨A,hA⟩ := ih R hR
  let U := insert p Q
  refine ⟨A ∪ coeffTests Q ∪ endTests U (-1) ∪ endTests U 1,?_⟩
  intro x y h s hs
  have test {T : Finset (MvPolynomial I ℝ)}
      (hT : T ⊆ A ∪ coeffTests Q ∪ endTests U (-1) ∪ endTests U 1) : Tests T x y :=
    fun a ha => h a (hT ha)
  have shrink (t : ℝ) (hu : Agree Q x y s t)
      (hp : Same ((spec x p).eval s) ((spec y p).eval t)) : Agree P x y s t := by
    intro q hmem
    by_cases hqp : q = p
    · subst q; exact hp
    exact hu q (hrest _ hmem hqp)
  have ends (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (he : Stop Q x u) :
      ∃ v ∈ Icc (-1 : ℝ) 1, Agree Q x y u v ∧ Same ((spec x p).eval u) ((spec y p).eval v) := by
    have boundary (hb : Tests (endTests U u) x y) :
        Agree Q x y u u ∧ Same ((spec x p).eval u) ((spec y p).eval u) :=
      ⟨fun q hq' => endpoint hb q (Finset.mem_insert_of_mem hq'),endpoint hb p (Finset.mem_insert_self _ _)⟩
    rcases he with rfl|rfl|hr
    · exact ⟨_,hu,boundary (test (by intro a ha; simp [ha]))⟩
    · exact ⟨_,hu,boundary (test (by intro a ha; simp [ha]))⟩
    obtain ⟨v,hv,hg⟩ := hA x y (test (by intro a ha; simp [ha])) u hu
    exact ⟨v,hv,fun q hm => hg q (Finset.mem_union_left _ hm),
      hroot x y u v (test (by intro a ha; simp [ha])) hg hr⟩
  by_cases hstop : Stop Q x s
  · obtain ⟨t,ht,hg,hp⟩ := ends s hs hstop
    exact ⟨t,ht,shrink _ hg hp⟩
  obtain ⟨a,b,ha,hb,he,hf,hab,hcell,hsign⟩ := partition Q x hs hstop
  obtain ⟨c,hc,hl,hpl⟩ := ends a ha he
  obtain ⟨d,hd,hr,hpr⟩ := ends b hb hf
  obtain ⟨t,ht,hg,hp⟩ := sweep hD hdp hab hcell hsign hl hr hpl hpr
  exact ⟨t,ht.bounds hc hd,shrink _ hg hp⟩

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
