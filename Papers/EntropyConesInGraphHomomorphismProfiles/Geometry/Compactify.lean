import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEBasic

/-! # Encoding one unrestricted witness on a closed interval

The substitution s ↦ s / (1 - s²) covers the real line on (-1, 1).
Along with every cleared numerator, keep the denominator as a sign test.
A matched witness then stays away from both poles.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section

open Polynomial
variable {I : Type}

private def changeVar (s : ℝ) := s / (1 - s ^ 2)

private theorem witness (z : Unit → ℝ) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 - s^2 ∧ (fun _ : Unit => changeVar s) = z := by
  let f (s : ℝ) := s - z () * (1 - s^2)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo (f (-1)) (f 1) := by
    norm_num [f, Set.mem_Ioo]
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn h0
  have hd : 0 < 1 - s^2 := by
    nlinarith [mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)]
  refine ⟨s, Set.Ioo_subset_Icc_self hs, hd, ?_⟩
  funext u
  cases u
  exact (div_eq_iff hd.ne').mpr (sub_eq_zero.mp he)

private def gate (I : Type) : Param I := 1 - X ^ 2

private theorem gate_eval (x : I → ℝ) (s : ℝ) :
    (spec x (gate I)).eval s = 1 - s ^ 2 := by simp [spec, gate]

/-- Denominator exponents may depend on the test polynomial but never on
its parameters. In particular specializations dropping degree are harmless. -/
private theorem numerator (p : MvPolynomial (I ⊕ Unit) ℝ) :
    ∃ (a : Param I) (n : ℕ), ∀ (x : I → ℝ) (s : ℝ), 0 < 1 - s^2 →
      (spec x a).eval s =
        MvPolynomial.eval (Sum.elim x (fun _ => changeVar s)) p * (1 - s^2)^n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C (MvPolynomial.C c), 0, fun _ _ _ => by simp [spec]⟩
  | add p q ih jh =>
    obtain ⟨a,n,ha⟩ := ih
    obtain ⟨b,m,hb⟩ := jh
    refine ⟨a * gate I ^ m + b * gate I ^ n, n + m, fun x s hs => ?_⟩
    have he (u : Param I) (k : ℕ) :
        (spec x (u * gate I ^ k)).eval s = (spec x u).eval s * (1 - s^2)^k := by
      simp [spec, gate]
    rw [show spec x (a * gate I ^ m + b * gate I ^ n) =
        spec x (a * gate I ^ m) + spec x (b * gate I ^ n) by simp [spec],
      eval_add, he, he, ha x s hs, hb x s hs, map_add, pow_add]
    ring
  | mul_X p i ih =>
    obtain ⟨a,n,ha⟩ := ih
    cases i with
    | inl i =>
      refine ⟨a * C (MvPolynomial.X i), n, fun x s hs => ?_⟩
      rw [show (spec x (a * C (MvPolynomial.X i))).eval s =
          (spec x a).eval s * x i by simp [spec],
        ha x s hs, map_mul, MvPolynomial.eval_X, Sum.elim_inl]
      ring
    | inr _ =>
      refine ⟨a * X, n+1, fun x s hs => ?_⟩
      rw [show (spec x (a * X)).eval s = (spec x a).eval s * s by simp [spec],
        ha x s hs, map_mul, MvPolynomial.eval_X, Sum.elim_inr, pow_succ, changeVar]
      field_simp
      ring

/-- Agreement on an interval suffices to transfer the existence of an
arbitrary real witness for a finite Boolean combination of sign tests. -/
theorem compactify {T : Set (I ⊕ Unit → ℝ)} (h : Applications.Semialgebraic T) :
    ∃ P : Finset (Param I), ∀ x y : I → ℝ,
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ t ∈ Set.Icc (-1 : ℝ) 1, Agree P x y s t) →
      (∃ z : Unit → ℝ, Sum.elim x z ∈ T) → (∃ z : Unit → ℝ, Sum.elim y z ∈ T) := by
  obtain ⟨A,_,p,accept,hp⟩ := h
  choose a n ha using fun i => numerator (p i)
  refine ⟨insert (gate I) (Finset.univ.image a), ?_⟩
  rintro x y hxy ⟨z,hz⟩
  obtain ⟨s,hs,hs',rfl⟩ := witness z
  obtain ⟨t,_,ht⟩ := hxy s hs
  have ht' := (ht (gate I) (Finset.mem_insert_self _ _)).2
  rw [gate_eval,gate_eval] at ht'
  have hpos := ht'.mp hs'
  refine ⟨fun _ => changeVar t, (hp _).mpr ?_⟩
  have he : (fun i => decide (0 < MvPolynomial.eval
      (Sum.elim x (fun _ => changeVar s)) (p i))) =
      (fun i => decide (0 < MvPolynomial.eval (Sum.elim y (fun _ => changeVar t)) (p i))) := by
    funext i
    apply decide_eq_decide.mpr
    have hi := (ht (a i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a
      (Finset.mem_univ i)))).2
    rwa [ha i x s hs', ha i y t hpos, mul_pos_iff_of_pos_right (pow_pos hs' _),
      mul_pos_iff_of_pos_right (pow_pos hpos _)] at hi
  rw [← he]
  exact (hp _).mp hz

#print axioms compactify

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
