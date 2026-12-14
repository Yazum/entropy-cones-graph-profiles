import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEMiddle

/-! # Transfer a sign condition from matching endpoints of a root-free interval

The two images of the endpoints do not need to be in the same order.
Signs between them are recovered by descending through the derivatives.
-/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section
open Polynomial Set

variable {I : Type} {Q : Finset (Param I)} {x y : I → ℝ} {a s b c d : ℝ}

theorem derivative_middle {p : Param I} (hm : Mid a s b)
    (hd : ∀ u, Mid a u b →
      Same ((spec x (derivative p)).eval s) ((spec x (derivative p)).eval u)) :
    Mid ((spec x p).eval a) ((spec x p).eval s) ((spec x p).eval b) := by
  apply hm.poly
  simpa only [spec,derivative_map] using hd

theorem transfer_interval (hq : ClosedUnderD Q) (hs : s ∈ Ioo a b)
    (hcell : ∀ u ∈ Ioo a b, Agree Q x x s u)
    (hsign : ∀ q ∈ Q, 0 ≤ (spec x q).eval a * (spec x q).eval b)
    (hl : Agree Q x y a c) (hr : Agree Q x y b d) :
    ∀ t, Mid c t d → Agree Q x y s t := by
  have source (u : ℝ) (hu : Mid a u b) : Agree Q x x s u := by
    have hab := hs.1.trans hs.2
    exact hcell u (by unfold Mid at hu; simp only [mem_Ioo]; grind)
  have transfer (n : ℕ) (q : Param I) (hdeg : q.natDegree ≤ n) (hmem : q ∈ Q) :
      ∀ t, Mid c t d → Same ((spec x q).eval s) ((spec y q).eval t) := by
    induction n generalizing q with
    | zero =>
      have h := hl q hmem
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at h ⊢
      simpa only [spec,Polynomial.map_C,eval_C,forall_const] using
        (fun (t : ℝ) (_ : Mid c t d) => h)
    | succ n ih =>
      have mem := hq q hmem
      have succCase (u : ℝ) (hu : Mid c u d) :=
        ih (derivative q) ((natDegree_derivative_le q).trans (Nat.sub_le_iff_le_add.mpr hdeg))
          mem u hu
      intro t ht
      apply same_middle (hl q hmem) (hr q hmem) _ _ (hsign q hmem)
      · exact derivative_middle (Or.inl hs) (fun u hu => source u hu _ mem)
      · exact derivative_middle ht fun u hu => (succCase t ht).symm.trans (succCase u hu)
  exact fun t ht q hq => transfer _ q le_rfl hq t ht

theorem sweep {p : Param I} (hq : ClosedUnderD Q) (hp : derivative p ∈ Q)
    (hs : s ∈ Ioo a b) (hcell : ∀ u ∈ Ioo a b, Agree Q x x s u)
    (hsign : ∀ q ∈ Q, 0 ≤ (spec x q).eval a * (spec x q).eval b)
    (hl : Agree Q x y a c) (hr : Agree Q x y b d)
    (pl : Same ((spec x p).eval a) ((spec y p).eval c))
    (pr : Same ((spec x p).eval b) ((spec y p).eval d)) :
    ∃ t, Mid c t d ∧ Agree Q x y s t ∧ Same ((spec x p).eval s) ((spec y p).eval t) := by
  have target := transfer_interval hq hs hcell hsign hl hr
  have hab := hs.1.trans hs.2
  have h : Mid ((spec x p).eval a) ((spec x p).eval s) ((spec x p).eval b) :=
    derivative_middle (Or.inl hs) fun u hu =>
      hcell u (by unfold Mid at hu; simp only [mem_Ioo]; grind) _ hp
  obtain ⟨t,ht,ht'⟩ := realize_middle (spec y p) pl pr h fun t ht =>
    derivative_middle ht fun u hu => (target t ht _ hp).symm.trans (target u hu _ hp)
  exact ⟨t,ht,target t ht,ht'⟩

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
