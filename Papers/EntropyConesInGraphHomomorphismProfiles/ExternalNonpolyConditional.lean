import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalNonpolyFamily

/-! # The conditional consequence of the Matúš inequalities -/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

variable {I : Type*} [DecidableEq I]

theorem cmi_comm (h : Finset I → ℝ) (A B C : Finset I) :
    cmi h A B C = cmi h B A C := by
  unfold cmi
  rw [Finset.union_comm A B]
  ring

theorem mi_comm (h : Finset I → ℝ) (A B : Finset I) :
    mi h A B = mi h B A := cmi_comm h A B ∅

/-- A genuine infinite family forces the conditional Ingleton inequality.
No interchange of a limit with a varying entropy vector is involved. -/
theorem conditional_ingleton_of_matus (h : Finset I → ℝ)
    (A B C D : Finset I)
    (hfamily : ∀ s : ℕ, 0 ≤ matusDefect s h C D B A)
    (hBC_D : cmi h B C D = 0) (hCD_B : cmi h C D B = 0) :
    0 ≤ ingleton h A B C D := by
  by_contra hn
  have hneg : ingleton h A B C D < 0 := lt_of_not_ge hn
  obtain ⟨s, hs⟩ := exists_nat_gt (cmi h D B C / (-ingleton h A B C D))
  have hlarge := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hs
  have hCB_D : cmi h C B D = 0 := by rw [cmi_comm, hBC_D]
  have hb := hfamily s
  unfold matusDefect at hb
  rw [hCD_B, hCB_D, mi_comm h B A] at hb
  unfold ingleton at hlarge
  rw [hCD_B] at hlarge
  nlinarith

#print axioms conditional_ingleton_of_matus

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
