import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostRealizations
import Papers.EntropyConesInGraphHomomorphismProfiles.TableProjectionLaws

/-! # Exact orders and densities of the two table hosts -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable (T : QuasiUniformTable I)

omit [Fintype I] in
theorem alphabet_card_pos (i : I) : 0 < Fintype.card (T.alphabet i) := by
  letI : Nonempty (T.alphabet i) := ⟨(Classical.arbitrary T.rows).1 i⟩
  exact Fintype.card_pos

/-- One joint row vertex, one vertex per alphabet letter, and singleton other
vertex types. Unused letters, when present, admit no template homomorphism. -/
abbrev countGraph (H : SimpleGraph (Label I J)) := graph T 1 (fun _ => 1) (fun _ => 1) H

theorem homCount_countGraph (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    homCount H (countGraph T H) = T.rows.card := by
  simpa using homCount_eq T 1 (fun _ => 1) (fun _ => 1) H hH hstar

/-- All vertex types have the same prescribed positive size R. -/
abbrev densityGraph (R : ℕ) (H : SimpleGraph (Label I J)) :=
  graph T (R / T.rows.card) (fun i => R / Fintype.card (T.alphabet i)) (fun _ => R) H

theorem vertex_card (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ) :
    Fintype.card (Vertex T c₀ c d) =
      T.rows.card * c₀ + (∑ i, Fintype.card (T.alphabet i) * c i) + ∑ j, d j := by
  simp only [← Nat.card_eq_fintype_card, Vertex, Nat.card_sum, Nat.card_prod,
    Nat.card_sigma, Nat.card_fin, Nat.add_assoc]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem label_card : Fintype.card (Label I J) = 1 + Fintype.card I + Fintype.card J := by
  simp only [Label, Fintype.card_sum, Fintype.card_option]
  omega

theorem densityHost_card (R : ℕ) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R) :
    Fintype.card (Vertex T (R / T.rows.card)
      (fun i => R / Fintype.card (T.alphabet i)) (fun _ : J => R)) =
        Fintype.card (Label I J) * R := by
  rw [vertex_card, label_card]
  simp only [Nat.mul_div_cancel' hrow, Nat.mul_div_cancel' (halpha _),
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem homCount_densityHost_mul_alphabets (R : ℕ) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    homCount H (densityGraph T R H) * (∏ i, Fintype.card (T.alphabet i)) =
      R ^ Fintype.card (Label I J) := by
  rw [homCount_eq T _ _ _ H hH hstar]
  rw [Nat.mul_div_cancel' hrow]
  have hc : (∏ i, R / Fintype.card (T.alphabet i)) *
      (∏ i, Fintype.card (T.alphabet i)) = R ^ Fintype.card I := by
    rw [← Finset.prod_mul_distrib]
    simp only [Nat.div_mul_cancel (halpha _), Finset.prod_const, Finset.card_univ]
  simp only [Finset.prod_const, Finset.card_univ]
  calc
    (R * ∏ i, R / Fintype.card (T.alphabet i)) * R ^ Fintype.card J *
        (∏ i, Fintype.card (T.alphabet i)) =
      R * ((∏ i, R / Fintype.card (T.alphabet i)) *
        (∏ i, Fintype.card (T.alphabet i))) * R ^ Fintype.card J := by ring
    _ = R * R ^ Fintype.card I * R ^ Fintype.card J := by rw [hc]
    _ = _ := by rw [label_card, pow_add, pow_add, pow_one]

/-- Equation (encoded-density), for the genuine ordinary host. -/
theorem homDensity_densityGraph (R : ℕ) (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    homDensity H (densityGraph T R H) =
      1 / ((Fintype.card (Label I J) : ℝ) ^ Fintype.card (Label I J) *
        ∏ i, (Fintype.card (T.alphabet i) : ℝ)) := by
  have hv : (Fintype.card (Label I J) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Label I J) := by rw [label_card]; omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hn : (∏ i, (Fintype.card (T.alphabet i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (alphabet_card_pos T i).ne')
  have hcount : (homCount H (densityGraph T R H) : ℝ) *
      (∏ i, (Fintype.card (T.alphabet i) : ℝ)) = (R : ℝ) ^ Fintype.card (Label I J) := by
    exact_mod_cast homCount_densityHost_mul_alphabets T R hrow halpha H hH hstar
  have hm := (eq_div_iff hn).mpr hcount
  unfold homDensity
  rw [Nat.card_eq_fintype_card, densityHost_card T R hrow halpha,
    Nat.card_eq_fintype_card, Nat.cast_mul, mul_pow, hm]
  field_simp

/-- An explicit positive common multiple; no rational divisibility is assumed. -/
def commonTypeSize : ℕ := T.rows.card * ∏ i, Fintype.card (T.alphabet i)

theorem commonTypeSize_pos : 0 < commonTypeSize T :=
  Nat.mul_pos (Finset.card_pos.mpr T.rows_nonempty)
    (Finset.prod_pos (fun i _ => alphabet_card_pos T i))

theorem rows_card_dvd_commonTypeSize : T.rows.card ∣ commonTypeSize T :=
  Nat.dvd_mul_right _ _

theorem alphabet_card_dvd_commonTypeSize (i : I) :
    Fintype.card (T.alphabet i) ∣ commonTypeSize T :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

#print axioms homCount_countGraph
#print axioms homDensity_densityGraph

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles



