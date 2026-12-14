import Papers.EntropyConesInGraphHomomorphismProfiles.NormalizedEntropyCoordinates
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # The manuscript's finite profile coordinates and flat inverses

The observation index has one H coordinate, one D_A for each nonempty subset,
and T_1,T_2. The count and density moment logarithms have opposite signs.
These are algebraic coordinate identities, independent of any realizability
claim about a graph cone.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

abbrev ProfileIndex (I : Type*) := Unit ⊕ (NonemptySubset I ⊕ Fin 2)

variable {I K : Type*} [Fintype I] [CommRing K]

def profileBase : (ProfileIndex I → K) →ₗ[K] K :=
  LinearMap.proj (Sum.inl ())

def profileQ : (ProfileIndex I → K) →ₗ[K] (NonemptySubset I → K) :=
  LinearMap.pi fun A => (2 : K) • profileBase - LinearMap.proj (Sum.inr (Sum.inl A))

def profileQSum : (ProfileIndex I → K) →ₗ[K] K :=
  ∑ A : NonemptySubset I, (LinearMap.proj A).comp profileQ

def profileMomentLogDensity (j : Fin 2) : (ProfileIndex I → K) →ₗ[K] K :=
  (1 + ((j.1 + 1 : ℕ) : K) * (Fintype.card (NonemptySubset I) : K)) • profileBase -
    ((j.1 + 1 : ℕ) : K) • profileQSum - LinearMap.proj (Sum.inr (Sum.inr j))

def profileMomentLogCount (j : Fin 2) : (ProfileIndex I → K) →ₗ[K] K :=
  -profileMomentLogDensity j

def flatProfile : (K × (NonemptySubset I → K)) →ₗ[K] (ProfileIndex I → K) where
  toFun z a := match a with
    | Sum.inl _ => z.1
    | Sum.inr (Sum.inl A) => 2 * z.1 - z.2 A
    | Sum.inr (Sum.inr j) =>
        (1 + ((j.1 + 1 : ℕ) : K) * Fintype.card (NonemptySubset I)) * z.1 -
          ((j.1 + 1 : ℕ) : K) * ∑ A, z.2 A
  map_add' z w := by
    funext a
    rcases a with _ | (A | j)
    · rfl
    · change 2 * (z.1 + w.1) - (z.2 A + w.2 A) =
        (2 * z.1 - z.2 A) + (2 * w.1 - w.2 A)
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      ring
  map_smul' c z := by
    funext a
    rcases a with _ | (A | j)
    · rfl
    · change 2 * (c * z.1) - c * z.2 A = c * (2 * z.1 - z.2 A)
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      ring

@[simp] theorem profileBase_flat (z : K × (NonemptySubset I → K)) :
    profileBase (flatProfile z) = z.1 := rfl

@[simp] theorem profileQ_flat (z : K × (NonemptySubset I → K)) :
    profileQ (flatProfile z) = z.2 := by
  funext A
  change 2 * z.1 - (2 * z.1 - z.2 A) = z.2 A
  ring

@[simp] theorem profileQSum_apply (y : ProfileIndex I → K) :
    profileQSum y = ∑ A, profileQ y A := by
  simp [profileQSum]

@[simp] theorem profileMomentLogDensity_flat (z : K × (NonemptySubset I → K)) (j : Fin 2) :
    profileMomentLogDensity j (flatProfile z) = 0 := by
  simp only [profileMomentLogDensity, LinearMap.sub_apply, LinearMap.smul_apply,
    profileBase_flat, profileQSum_apply, profileQ_flat, LinearMap.proj_apply,
    smul_eq_mul]
  change _ - _ - ((1 + ((j.1 + 1 : ℕ) : K) * Fintype.card (NonemptySubset I)) * z.1 -
    ((j.1 + 1 : ℕ) : K) * ∑ A, z.2 A) = 0
  ring

@[simp] theorem profileMomentLogCount_flat (z : K × (NonemptySubset I → K)) (j : Fin 2) :
    profileMomentLogCount j (flatProfile z) = 0 := by
  simp [profileMomentLogCount]

theorem flatProfile_injective :
    Function.Injective (flatProfile : (K × (NonemptySubset I → K)) → (ProfileIndex I → K)) := by
  intro z w h
  exact Prod.ext (by simpa using congrArg profileBase h) (by simpa using congrArg profileQ h)

theorem flatProfile_reconstruct (y : ProfileIndex I → K)
    (hy : ∀ j, profileMomentLogDensity j y = 0) :
    flatProfile (profileBase y, profileQ y) = y := by
  funext a
  rcases a with u | (A | j)
  · cases u
    rfl
  · change 2 * profileBase y - (2 * profileBase y - y (Sum.inr (Sum.inl A))) = _
    ring
  · have hj := hy j
    change (1 + ((j.1 + 1 : ℕ) : K) * Fintype.card (NonemptySubset I)) * profileBase y -
      ((j.1 + 1 : ℕ) : K) * profileQSum y - y (Sum.inr (Sum.inr j)) = 0 at hj
    rw [profileQSum_apply] at hj
    exact sub_eq_zero.mp hj

theorem nonemptySubset_card :
    Fintype.card (NonemptySubset I) + 1 = 2 ^ Fintype.card I := by
  have h := Fintype.card_subtype_compl (fun A : Finset I => A = ∅)
  have hpos : 1 ≤ 2 ^ Fintype.card I := Nat.one_le_pow _ _ (by decide)
  have hc : Fintype.card (NonemptySubset I) = 2 ^ Fintype.card I - 1 := by
    simpa only [NonemptySubset, ← Finset.nonempty_iff_ne_empty, Fintype.card_unique,
      Fintype.card_finset] using h
  omega

theorem profileIndex_card :
    Fintype.card (ProfileIndex I) = 2 ^ Fintype.card I + 2 := by
  simp only [ProfileIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have h := nonemptySubset_card (I := I)
  omega

end

#print axioms flatProfile_reconstruct
#print axioms profileIndex_card

end EntropyConesInGraphHomomorphismProfiles

