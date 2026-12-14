import Papers.EntropyConesInGraphHomomorphismProfiles.Geometry.QEBasic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Recovering signs between consecutive roots by the mean value theorem -/

namespace EntropyConesInGraphHomomorphismProfiles.Geometry.QE
noncomputable section
open Polynomial Set

def Mid (a s b : ℝ) : Prop :=
  (a < s ∧ s < b) ∨ (b < s ∧ s < a) ∨ (a = s ∧ s = b)

variable {a b s c d t : ℝ}

theorem Mid.rev (h : Mid a s b) : Mid b s a := by unfold Mid at *; grind

theorem Mid.bounds (h : Mid a s b) {l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    s ∈ Icc l u := by
  simp only [Mid,mem_Icc] at *
  grind

theorem Mid.poly (h : Mid a s b) (p : Polynomial ℝ)
    (hd : ∀ u, Mid a u b → Same (p.derivative.eval s) (p.derivative.eval u)) :
    Mid (p.eval a) (p.eval s) (p.eval b) := by
  have aux {a b : ℝ} (hal : a < s) (hbr : s < b)
      (he : ∀ u, Mid a u b → Same (p.derivative.eval s) (p.derivative.eval u)) :
      Mid (p.eval a) (p.eval s) (p.eval b) := by
    obtain ⟨l,hl,el⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
      (fun t => p.derivative.eval t) hal p.continuous.continuousOn (fun t _ => p.hasDerivAt t)
    obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
      (fun t => p.derivative.eval t) hbr p.continuous.continuousOn (fun t _ => p.hasDerivAt t)
    have hz := (he l (Or.inl ⟨hl.1,hl.2.trans hbr⟩)).symm.trans
      (he r (Or.inl ⟨hal.trans hr.1,hr.2⟩))
    rw [el,er] at hz
    have hz' := hz.neg
    have hp := hz.2
    rw [div_lt_iff₀ (sub_pos.mpr hal),div_lt_iff₀ (sub_pos.mpr hbr),
      zero_mul,zero_mul,sub_neg,sub_neg] at hz'
    rw [lt_div_iff₀ (sub_pos.mpr hal),lt_div_iff₀ (sub_pos.mpr hbr),
      zero_mul,zero_mul,sub_pos,sub_pos] at hp
    unfold Mid
    grind
  rcases h with h|h|⟨rfl,rfl⟩
  · exact aux h.1 h.2 hd
  · exact (aux h.1 h.2 fun u hu => hd u hu.rev).rev
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem same_middle (hl : Same a c) (hr : Same b d) (h : Mid a s b) (g : Mid c t d)
    (hs : 0 ≤ a*b) : Same s t := by
  have hl' := hl.neg
  have hr' := hr.neg
  rw [mul_nonneg_iff] at hs
  unfold Mid at h g
  unfold Same at *
  grind

theorem mid_exists (a b : ℝ) : ∃ t, Mid a t b := by
  refine ⟨(a+b)/2,?_⟩
  unfold Mid
  rcases lt_trichotomy a b with h|h|h
  · left; constructor <;> linarith
  · right; right; constructor <;> linarith
  · right; left; constructor <;> linarith

theorem realize_middle (p : Polynomial ℝ) (hl : Same a (p.eval c)) (hr : Same b (p.eval d))
    (h : Mid a s b) (hm : ∀ u, Mid c u d → Mid (p.eval c) (p.eval u) (p.eval d)) : ∃ t, Mid c t d ∧ Same s (p.eval t) := by
  have aux {a b c d : ℝ} (hl : Same a (p.eval c)) (hr : Same b (p.eval d))
      (ha : a < 0) (hb : 0 < b) : ∃ t, Mid c t d ∧ Same s (p.eval t) := by
    have hc := hl.neg.mp ha
    have hd := hr.2.mp hb
    obtain ⟨v,hv,hs⟩ : ∃ v ∈ Ioo (p.eval c) (p.eval d), Same s v := by
      rcases lt_trichotomy s 0 with h|rfl|h
      · refine ⟨p.eval c / 2,⟨by linarith,by linarith⟩,?_⟩
        have : p.eval c / 2 < 0 := by linarith
        unfold Same
        grind
      · exact ⟨0,⟨hc,hd⟩,Same.refl _⟩
      · refine ⟨p.eval d / 2,⟨by linarith,by linarith⟩,?_⟩
        have : 0 < p.eval d / 2 := by linarith
        unfold Same
        grind
    rcases le_total c d with hcd|hdc
    · obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hcd p.continuous.continuousOn hv
      exact ⟨u,Or.inl hu,by rw [show p.eval u = v from he]; exact hs⟩
    · obtain ⟨u,hu,he⟩ := intermediate_value_Ioo' hdc p.continuous.continuousOn hv
      exact ⟨u,Or.inr (Or.inl hu),by rw [show p.eval u = v from he]; exact hs⟩
  by_cases hn : 0 ≤ a*b
  · obtain ⟨u,hu⟩ := mid_exists c d
    exact ⟨u,hu,same_middle hl hr h (hm u hu) hn⟩
  rw [not_le,mul_neg_iff] at hn
  rcases hn with h'|h'
  · obtain ⟨t,ht,he⟩ := aux hr hl h'.2 h'.1
    exact ⟨t,ht.rev,he⟩
  · exact aux hl hr h'.1 h'.2

end
end EntropyConesInGraphHomomorphismProfiles.Geometry.QE
