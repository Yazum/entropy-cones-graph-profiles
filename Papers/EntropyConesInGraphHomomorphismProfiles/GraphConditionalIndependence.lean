import Papers.EntropyConesInGraphHomomorphismProfiles.GraphConditionalFibers
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformConditionalProducts
import Papers.EntropyConesInGraphHomomorphismProfiles.DensityConstraintPowers

/-! # Independent roots give the manuscript's actual conditional product law -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] {k : ℕ}

/-- Conditional independence is proved by a bijection of concrete extension
fibers, and therefore allows zero-probability root assignments. -/
theorem homRootVariables_conditionallyIndependent
    (H : SimpleGraph V) (G : SimpleGraph W) [Nonempty (H →g G)]
    (r : (I × Fin k) ↪ V) (hroot : H.IsIndepSet (Set.range r)) :
    HasConditionallyIndependentCoordinates (uniformFiniteWeight (H →g G))
      (homRootVariables H G r) (homNonrootVariables H G r) := by
  intro y hy
  have hp := lt_of_le_of_ne
    (finitePushforward_nonneg (fun f => (uniformFiniteWeight_pos f).le)
      (homNonrootVariables H G r) y) (Ne.symm hy)
  obtain ⟨f₀, hf₀, _⟩ := (finitePushforward_pos_iff
    (fun f => (uniformFiniteWeight_pos f).le) (homNonrootVariables H G r) y).mp hp
  subst y
  let e := homNonrootFiberEquiv H G r hroot f₀
  letI (i : I) : Nonempty (AllowedRootGroup H G r (homNonrootVariables H G r f₀) i) :=
    ⟨e ⟨f₀, rfl⟩ i⟩
  apply conditional_uniform_product_of_equiv (homNonrootVariables H G r)
    (homNonrootVariables H G r f₀) (homRootVariables H G r) e (fun _ z => z.1)
  intro z i
  exact congrArg (fun a => (a i).1) (e.apply_symm_apply z)

/-- Source `eq:ellpenalty` for the actual uniform homomorphism law, before
rewriting the collision coordinates by the graph count/density identities. -/
theorem homRootVariables_densityExcess_nonneg
    (H : SimpleGraph V) (G : SimpleGraph W) [Nonempty (H →g G)]
    (r : (I × Fin k) ↪ V) (hroot : H.IsIndepSet (Set.range r))
    (hI : 0 < Fintype.card I) :
    0 ≤ uniformLawDensityExcess (homRootVariables H G r) (homNonrootVariables H G r) +
      (Fintype.card I : ℝ) * momentPenaltyU (uniformFiniteWeight (H →g G))
        (uniformLawFactors (homRootVariables H G r)) +
      (3 * (Fintype.card I : ℝ) / 2) * momentPenaltyV (uniformFiniteWeight (H →g G))
        (uniformLawFactors (homRootVariables H G r)) := by
  exact uniformLaw_densityExcess_nonneg hI (homRootVariables H G r) (homNonrootVariables H G r)
    (homRoot_nonroot_joint_injective H G r) (homRootVariables_conditionallyIndependent H G r hroot)

#print axioms homRootVariables_conditionallyIndependent
#print axioms homRootVariables_densityExcess_nonneg

end

end EntropyConesInGraphHomomorphismProfiles
