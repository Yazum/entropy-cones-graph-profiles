import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Integer-coefficient entropy and relative-entropy coordinates

This is the algebraic part of `lem:isomorphism` in the fixed 2026-11-26
manuscript. The same formulas work over every commutative ring and the forward
map is its own inverse. No entropy-cone preservation theorem is assumed here.
The empty coordinate is retained explicitly.
-/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

abbrev SetFunction (I K : Type*) := Finset I → K

def modularMap : (I → K) →ₗ[K] SetFunction I K where
  toFun b A := ∑ i ∈ A, b i
  map_add' b c := by
    ext A
    simp [Finset.sum_add_distrib]
  map_smul' c b := by
    ext A
    simp [Finset.mul_sum]

def singletonMap : SetFunction I K →ₗ[K] (I → K) :=
  LinearMap.pi fun i => LinearMap.proj {i}

def lastIncrementMap : SetFunction I K →ₗ[K] (I → K) :=
  LinearMap.pi fun i : I =>
    (LinearMap.proj (Finset.univ : Finset I) : SetFunction I K →ₗ[K] K) -
      LinearMap.proj (Finset.univ.erase i)

def totalCorrelationMap : SetFunction I K →ₗ[K] SetFunction I K :=
  modularMap.comp singletonMap - LinearMap.id

def tightPartMap : SetFunction I K →ₗ[K] SetFunction I K :=
  LinearMap.id - modularMap.comp lastIncrementMap

def entropyRelativeMap : SetFunction I K →ₗ[K] SetFunction I K :=
  totalCorrelationMap + modularMap.comp lastIncrementMap

omit [Fintype I] [DecidableEq I] in
@[simp] theorem modularMap_apply (b : I → K) (A : Finset I) :
    modularMap b A = ∑ i ∈ A, b i := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem singletonMap_apply (h : SetFunction I K) (i : I) :
    singletonMap h i = h {i} := rfl

@[simp] theorem lastIncrementMap_apply (h : SetFunction I K) (i : I) :
    lastIncrementMap h i = h Finset.univ - h (Finset.univ.erase i) := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem totalCorrelationMap_apply (h : SetFunction I K) (A : Finset I) :
    totalCorrelationMap h A = (∑ i ∈ A, h {i}) - h A := rfl

@[simp] theorem tightPartMap_apply (h : SetFunction I K) (A : Finset I) :
    tightPartMap h A = h A - ∑ i ∈ A, (h Finset.univ - h (Finset.univ.erase i)) := rfl

@[simp] theorem entropyRelativeMap_apply (h : SetFunction I K) (A : Finset I) :
    entropyRelativeMap h A = (∑ i ∈ A, h {i}) - h A +
      ∑ i ∈ A, (h Finset.univ - h (Finset.univ.erase i)) := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem singleton_modular (b : I → K) :
    singletonMap (modularMap b) = b := by
  ext i
  simp

@[simp] theorem lastIncrement_modular (b : I → K) :
    lastIncrementMap (modularMap b) = b := by
  ext i
  simp only [lastIncrementMap_apply, modularMap_apply]
  exact sub_eq_iff_eq_add.mpr ((Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)).symm.trans
    (add_comm _ _))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem totalCorrelation_modular (b : I → K) :
    totalCorrelationMap (modularMap b) = 0 := by
  change modularMap (singletonMap (modularMap b)) - modularMap b = 0
  rw [singleton_modular, sub_self]

@[simp] theorem lastIncrement_tightPart (h : SetFunction I K) :
    lastIncrementMap (tightPartMap h) = 0 := by
  change lastIncrementMap (h - modularMap (lastIncrementMap h)) = 0
  rw [map_sub, lastIncrement_modular, sub_self]

theorem tightPart_is_tight (h : SetFunction I K) (i : I) :
    tightPartMap h Finset.univ = tightPartMap h (Finset.univ.erase i) := by
  have hi := congrFun (lastIncrement_tightPart h) i
  simpa only [lastIncrementMap_apply, Pi.zero_apply, sub_eq_zero] using hi

@[simp] theorem totalCorrelation_tightPart (h : SetFunction I K) :
    totalCorrelationMap (tightPartMap h) = totalCorrelationMap h := by
  change totalCorrelationMap (h - modularMap (lastIncrementMap h)) = _
  rw [map_sub, totalCorrelation_modular, sub_zero]

theorem tight_modular_decomposition (h : SetFunction I K) :
    tightPartMap h + modularMap (lastIncrementMap h) = h := by
  change (h - modularMap (lastIncrementMap h)) + modularMap (lastIncrementMap h) = h
  exact sub_add_cancel _ _

@[simp] theorem singleton_entropyRelative (h : SetFunction I K) :
    singletonMap (entropyRelativeMap h) = lastIncrementMap h := by
  ext i
  simp

@[simp] theorem lastIncrement_entropyRelative (h : SetFunction I K) :
    lastIncrementMap (entropyRelativeMap h) = singletonMap h := by
  change lastIncrementMap
    (modularMap (singletonMap h) - h + modularMap (lastIncrementMap h)) = _
  rw [map_add, map_sub, lastIncrement_modular, lastIncrement_modular, sub_add_cancel]

theorem entropyRelative_involutive :
    Function.Involutive (entropyRelativeMap : SetFunction I K → SetFunction I K) := by
  intro h
  change modularMap (singletonMap (entropyRelativeMap h)) - entropyRelativeMap h +
    modularMap (lastIncrementMap (entropyRelativeMap h)) = h
  rw [singleton_entropyRelative, lastIncrement_entropyRelative]
  change modularMap (lastIncrementMap h) -
    (modularMap (singletonMap h) - h + modularMap (lastIncrementMap h)) +
      modularMap (singletonMap h) = h
  abel

def entropyRelativeEquiv : SetFunction I K ≃ₗ[K] SetFunction I K :=
  { entropyRelativeMap with
    invFun := entropyRelativeMap
    left_inv := entropyRelative_involutive
    right_inv := entropyRelative_involutive }

@[simp] theorem entropyRelative_empty (h : SetFunction I K) :
    entropyRelativeMap h ∅ = -h ∅ := by
  simp

@[simp] theorem entropyRelative_modular (b : I → K) :
    entropyRelativeMap (modularMap b) = modularMap b := by
  change totalCorrelationMap (modularMap b) +
    modularMap (lastIncrementMap (modularMap b)) = modularMap b
  rw [totalCorrelation_modular, lastIncrement_modular, zero_add]

@[simp] theorem entropyRelative_totalCorrelation (h : SetFunction I K) :
    entropyRelativeMap (totalCorrelationMap h) = tightPartMap h := by
  change entropyRelativeMap (modularMap (singletonMap h) - h) =
    h - modularMap (lastIncrementMap h)
  rw [map_sub, entropyRelative_modular]
  change modularMap (singletonMap h) -
    (modularMap (singletonMap h) - h + modularMap (lastIncrementMap h)) =
      h - modularMap (lastIncrementMap h)
  abel

theorem entropyRelative_decomposition (h : SetFunction I K) :
    entropyRelativeMap h =
      totalCorrelationMap (tightPartMap h) + modularMap (lastIncrementMap h) := by
  rw [totalCorrelation_tightPart]
  rfl

theorem entropyRelative_preserves_normalization (h : SetFunction I K)
    (hzero : h ∅ = 0) : entropyRelativeMap h ∅ = 0 := by
  rw [entropyRelative_empty, hzero, neg_zero]

#print axioms entropyRelative_involutive
#print axioms entropyRelative_totalCorrelation

end
end EntropyConesInGraphHomomorphismProfiles
