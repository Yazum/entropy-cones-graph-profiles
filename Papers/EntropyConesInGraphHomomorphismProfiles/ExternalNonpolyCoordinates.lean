import Papers.EntropyConesInGraphHomomorphismProfiles.ConditionalEntropyInequalities

/-!
# Information coordinates and the one-copy extension calculation

The five inequalities below are the Shannon calculation underlying the first
extension rule of Dougherty--Freiling--Zeger, Section IX.  They are purely
finite-dimensional algebra; existence of the required copy law is proved
separately from actual finite probability weights.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

/-- Conditional mutual information as a linear expression in subset entropies. -/
def cmi {I : Type*} [DecidableEq I] (h : Finset I → ℝ)
    (A B C : Finset I) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h C - h (A ∪ B ∪ C)

/-- Mutual information, retaining the empty-set coordinate explicitly. -/
def mi {I : Type*} [DecidableEq I] (h : Finset I → ℝ) (A B : Finset I) : ℝ :=
  cmi h A B ∅

/-- The Ingleton expression in the ordering used by the four-atom example. -/
def ingleton {I : Type*} [DecidableEq I] (h : Finset I → ℝ)
    (A B C D : Finset I) : ℝ :=
  cmi h C D A + cmi h C D B + mi h A B - mi h C D

/-- All conditional mutual information expressions are nonnegative. -/
def Shannon {I : Type*} [DecidableEq I] (h : Finset I → ℝ) : Prop :=
  ∀ A B C, 0 ≤ cmi h A B C

/-- A copy of coordinate 0 over coordinates 1 and 2, independent of
coordinates 0 and 3 given 1 and 2.  This is a property of entropy coordinates,
not an assumed existence theorem. -/
structure CopyConstraints (h : Finset (Fin 5) → ℝ) : Prop where
  single : h {4} = h {0}
  first : h {1, 4} = h {0, 1}
  second : h {2, 4} = h {0, 2}
  joint : h {1, 2, 4} = h {0, 1, 2}
  independent : cmi h {4} {0, 3} {1, 2} = 0

/-- The five one-copy Shannon bounds sufficient for the Matúš family.
Coordinates 0,1,2,3,4 denote A,B,C,D,R respectively. -/
theorem copy_step_inequalities (h : Finset (Fin 5) → ℝ)
    (hs : Shannon h) (hc : CopyConstraints h) :
    mi h {0} {1} ≤ cmi h {0} {2} {1} + cmi h {0} {1} {3} +
      mi h {0, 4} {1, 4} - cmi h {0, 4} {1, 4} {3} ∧
    0 ≤ cmi h {0} {1} {2} - cmi h {0, 4} {1, 4} {2, 4} ∧
    0 ≤ cmi h {0} {2} {1} - cmi h {0, 4} {2, 4} {1, 4} ∧
    mi h {0} {1} ≤ 2 * cmi h {0} {1} {2} + cmi h {0} {2} {1} +
      cmi h {1} {2} {0} + cmi h {0} {1} {3} + mi h {2} {3} -
      cmi h {1, 4} {2, 4} {0, 4} ∧
    0 ≤ cmi h {0} {1} {2} + mi h {2} {3} - mi h {2, 4} {3} := by
  obtain ⟨hc0, hc1, hc2, hc12, hci⟩ := hc
  have hs0 := hs {0} {1} ∅
  have hs1 := hs {0} {1} {2}
  have hs2 := hs {0} {1} {3}
  have hs3 := hs {0} {1} {2, 3}
  have hs4 := hs {0} {1} {4}
  have hs5 := hs {0} {1} {2, 4}
  have hs6 := hs {0} {1} {3, 4}
  have hs7 := hs {0} {1} {2, 3, 4}
  have hs8 := hs {0} {2} ∅
  have hs9 := hs {0} {2} {1}
  have hs10 := hs {0} {2} {3}
  have hs11 := hs {0} {2} {1, 3}
  have hs12 := hs {0} {2} {4}
  have hs13 := hs {0} {2} {1, 4}
  have hs14 := hs {0} {2} {3, 4}
  have hs15 := hs {0} {2} {1, 3, 4}
  have hs16 := hs {0} {3} ∅
  have hs17 := hs {0} {3} {1}
  have hs18 := hs {0} {3} {2}
  have hs19 := hs {0} {3} {1, 2}
  have hs20 := hs {0} {3} {4}
  have hs21 := hs {0} {3} {1, 4}
  have hs22 := hs {0} {3} {2, 4}
  have hs23 := hs {0} {3} {1, 2, 4}
  have hs24 := hs {0} {4} ∅
  have hs25 := hs {0} {4} {1}
  have hs26 := hs {0} {4} {2}
  have hs27 := hs {0} {4} {1, 2}
  have hs28 := hs {0} {4} {3}
  have hs29 := hs {0} {4} {1, 3}
  have hs30 := hs {0} {4} {2, 3}
  have hs31 := hs {0} {4} {1, 2, 3}
  have hs32 := hs {1} {2} ∅
  have hs33 := hs {1} {2} {0}
  have hs34 := hs {1} {2} {3}
  have hs35 := hs {1} {2} {0, 3}
  have hs36 := hs {1} {2} {4}
  have hs37 := hs {1} {2} {0, 4}
  have hs38 := hs {1} {2} {3, 4}
  have hs39 := hs {1} {2} {0, 3, 4}
  have hs40 := hs {1} {3} ∅
  have hs41 := hs {1} {3} {0}
  have hs42 := hs {1} {3} {2}
  have hs43 := hs {1} {3} {0, 2}
  have hs44 := hs {1} {3} {4}
  have hs45 := hs {1} {3} {0, 4}
  have hs46 := hs {1} {3} {2, 4}
  have hs47 := hs {1} {3} {0, 2, 4}
  have hs48 := hs {1} {4} ∅
  have hs49 := hs {1} {4} {0}
  have hs50 := hs {1} {4} {2}
  have hs51 := hs {1} {4} {0, 2}
  have hs52 := hs {1} {4} {3}
  have hs53 := hs {1} {4} {0, 3}
  have hs54 := hs {1} {4} {2, 3}
  have hs55 := hs {1} {4} {0, 2, 3}
  have hs56 := hs {2} {3} ∅
  have hs57 := hs {2} {3} {0}
  have hs58 := hs {2} {3} {1}
  have hs59 := hs {2} {3} {0, 1}
  have hs60 := hs {2} {3} {4}
  have hs61 := hs {2} {3} {0, 4}
  have hs62 := hs {2} {3} {1, 4}
  have hs63 := hs {2} {3} {0, 1, 4}
  have hs64 := hs {2} {4} ∅
  have hs65 := hs {2} {4} {0}
  have hs66 := hs {2} {4} {1}
  have hs67 := hs {2} {4} {0, 1}
  have hs68 := hs {2} {4} {3}
  have hs69 := hs {2} {4} {0, 3}
  have hs70 := hs {2} {4} {1, 3}
  have hs71 := hs {2} {4} {0, 1, 3}
  have hs72 := hs {3} {4} ∅
  have hs73 := hs {3} {4} {0}
  have hs74 := hs {3} {4} {1}
  have hs75 := hs {3} {4} {0, 1}
  have hs76 := hs {3} {4} {2}
  have hs77 := hs {3} {4} {0, 2}
  have hs78 := hs {3} {4} {1, 2}
  have hs79 := hs {3} {4} {0, 1, 2}
  simp only [mi, cmi, Finset.union_insert, Finset.union_singleton,
    Finset.union_empty] at *
  simp only [← Finset.insert_empty] at *
  simp only [Finset.insert_comm, Finset.insert_idem] at *
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

#print axioms copy_step_inequalities

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
