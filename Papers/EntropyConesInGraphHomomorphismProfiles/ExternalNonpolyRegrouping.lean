import Papers.EntropyConesInGraphHomomorphismProfiles.ExternalEntropyIdentities

/-! # Grouping finite observations into overlapping tuples -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace ExternalNonpoly

noncomputable section

variable {Ω I J : Type*} [Fintype Ω]
    {α : I → Type*} [∀ i, Fintype (α i)]

/-- A new coordinate may consist of any finite tuple of old coordinates. -/
def regroupObservation (X : Ω → ∀ i, α i) (S : J → Finset I)
    (x : Ω) (j : J) : ∀ i : S j, α i.1 :=
  restrictObservation X (S j) x

theorem entropyVector_regroup (w : Ω → ℝ) (X : Ω → ∀ i, α i)
    (S : J → Finset I) (A : Finset J) :
    entropyVector w (regroupObservation X S) A = entropyVector w X (A.biUnion S) := by
  apply finiteEntropy_pushforward_eq_of_same_fibers
  intro x y
  constructor
  · intro h
    funext i
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp i.property
    exact congrFun (congrFun h ⟨j, hj⟩) ⟨i.val, hij⟩
  · intro h
    funext j i
    exact congrFun h ⟨i.val, Finset.mem_biUnion.mpr ⟨j.val, j.property, i.property⟩⟩

/-- Overlapping grouping preserves exact entropicity; no positive-mass
assumption or disjointness of the coordinate groups is required. -/
theorem entropic_regroup {I J : Type} {h : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) (S : J → Finset I) :
    (fun A => h (A.biUnion S)) ∈ EntropicVectors J := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  have heq : (fun A => entropyVector w X (A.biUnion S)) =
      entropyVector w (regroupObservation X S) := by
    funext A
    exact (entropyVector_regroup w X S A).symm
  rw [heq]
  exact entropyVector_mem_entropic w hw hwsum _

#print axioms entropyVector_regroup
#print axioms entropic_regroup

end
end ExternalNonpoly
end EntropyConesInGraphHomomorphismProfiles
