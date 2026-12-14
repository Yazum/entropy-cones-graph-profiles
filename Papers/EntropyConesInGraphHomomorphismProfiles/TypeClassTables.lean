import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Exact finite type classes and their uniform projections

The coordinate-permutation orbit of a word is exactly its empirical type
class. Every letter observation maps this class onto the corresponding
marginal type class with equal fibers, including empty coordinate sets and
letters of zero empirical frequency.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {J Ω Ξ : Type*} [Fintype J]

local instance : Fintype (DomMulAct (Equiv.Perm J)) :=
  Fintype.ofEquiv (Equiv.Perm J) DomMulAct.mk

/-- All words with the same empirical type as a given word. -/
abbrev WordTypeClass (w : J → Ω) :=
  ↥(MulAction.orbit (DomMulAct (Equiv.Perm J)) w)

instance wordTypeClassFintype (w : J → Ω) : Fintype (WordTypeClass w) :=
  (Finite.finite_mulAction_orbit (M := DomMulAct (Equiv.Perm J)) w).fintype

instance wordTypeClassNonempty (w : J → Ω) : Nonempty (WordTypeClass w) :=
  ⟨⟨w, MulAction.mem_orbit_self w⟩⟩

omit [Fintype J] in
theorem mem_wordTypeClass_iff (w v : J → Ω) :
    v ∈ MulAction.orbit (DomMulAct (Equiv.Perm J)) w ↔
      ∃ σ : Equiv.Perm J, w ∘ σ = v := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨DomMulAct.mk.symm σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨DomMulAct.mk σ, hσ⟩

/-- Empirical multiplicity, including unused letters. -/
def wordCount (w : J → Ω) (a : Ω) : ℕ := Fintype.card {j // w j = a}

theorem wordCount_precompose (w : J → Ω) (σ : Equiv.Perm J) (a : Ω) :
    wordCount (w ∘ σ) a = wordCount w a := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv σ (fun _ => Iff.rfl)

/-- The orbit definition is precisely equality of all empirical counts. -/
theorem mem_wordTypeClass_iff_counts (w v : J → Ω) :
    v ∈ MulAction.orbit (DomMulAct (Equiv.Perm J)) w ↔
      ∀ a, wordCount v a = wordCount w a := by
  rw [mem_wordTypeClass_iff]
  constructor
  · rintro ⟨σ, rfl⟩ a
    exact wordCount_precompose w σ a
  · intro h
    let e (a : Ω) : {j // v j = a} ≃ {j // w j = a} := Fintype.equivOfCardEq (h a)
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

/-- Coordinate permutations preserve a type class. -/
def typeClassPermute (w : J → Ω) (σ : Equiv.Perm J) : WordTypeClass w ≃ WordTypeClass w where
  toFun x := ⟨x.1 ∘ σ, MulAction.mem_orbit_of_mem_orbit (DomMulAct.mk σ) x.2⟩
  invFun x := ⟨x.1 ∘ σ.symm, MulAction.mem_orbit_of_mem_orbit (DomMulAct.mk σ.symm) x.2⟩
  left_inv x := by apply Subtype.ext; funext j; simp [Function.comp_apply]
  right_inv x := by apply Subtype.ext; funext j; simp [Function.comp_apply]

omit [Fintype J] in
@[simp] theorem typeClassPermute_apply (w : J → Ω) (σ : Equiv.Perm J)
    (x : WordTypeClass w) (j : J) : (typeClassPermute w σ x).1 j = x.1 (σ j) := rfl

omit [Fintype J] in
theorem typeClassPermute_transitive (w : J → Ω) (x y : WordTypeClass w) :
    ∃ σ : Equiv.Perm J, typeClassPermute w σ x = y := by
  obtain ⟨ρ, hρ⟩ := (mem_wordTypeClass_iff w x.1).mp x.2
  obtain ⟨τ, hτ⟩ := (mem_wordTypeClass_iff w y.1).mp y.2
  refine ⟨τ.trans ρ.symm, ?_⟩
  apply Subtype.ext
  funext j
  change x.1 (ρ.symm (τ j)) = y.1 j
  rw [← hρ, ← hτ]
  simp

/-- A letter observation induces the true map of word type classes. -/
def typeClassMap (w : J → Ω) (f : Ω → Ξ) : WordTypeClass w → WordTypeClass (f ∘ w) :=
  fun x => ⟨f ∘ x.1, by
    obtain ⟨σ, hσ⟩ := (mem_wordTypeClass_iff w x.1).mp x.2
    apply (mem_wordTypeClass_iff _ _).mpr
    exact ⟨σ, by rw [← hσ]; rfl⟩⟩

omit [Fintype J] in
@[simp] theorem typeClassMap_apply (w : J → Ω) (f : Ω → Ξ)
    (x : WordTypeClass w) (j : J) : (typeClassMap w f x).1 j = f (x.1 j) := rfl

omit [Fintype J] in
theorem typeClassMap_surjective (w : J → Ω) (f : Ω → Ξ) :
    Function.Surjective (typeClassMap w f) := by
  intro y
  obtain ⟨σ, hσ⟩ := (mem_wordTypeClass_iff _ y.1).mp y.2
  refine ⟨⟨w ∘ σ, (mem_wordTypeClass_iff _ _).mpr ⟨σ, rfl⟩⟩, ?_⟩
  exact Subtype.ext hσ

omit [Fintype J] in
theorem typeClassMap_permute (w : J → Ω) (f : Ω → Ξ) (σ : Equiv.Perm J)
    (x : WordTypeClass w) :
    typeClassMap w f (typeClassPermute w σ x) =
      typeClassPermute (f ∘ w) σ (typeClassMap w f x) := rfl

/-- An explicit equivalence between two projected fibers in the same orbit. -/
def typeClassFiberEquiv (w : J → Ω) (f : Ω → Ξ) (σ : Equiv.Perm J)
    (y : WordTypeClass (f ∘ w)) :
    {x : WordTypeClass w // typeClassMap w f x = y} ≃
      {x : WordTypeClass w // typeClassMap w f x = typeClassPermute (f ∘ w) σ y} :=
  Equiv.subtypeEquiv (typeClassPermute w σ) (fun x => by
    rw [typeClassMap_permute]
    exact (typeClassPermute (f ∘ w) σ).injective.eq_iff.symm)

theorem typeClass_fiber_card_eq (w : J → Ω) (f : Ω → Ξ)
    (y z : WordTypeClass (f ∘ w)) :
    Fintype.card {x : WordTypeClass w // typeClassMap w f x = y} =
      Fintype.card {x : WordTypeClass w // typeClassMap w f x = z} := by
  obtain ⟨σ, hσ⟩ := typeClassPermute_transitive (f ∘ w) y z
  rw [← hσ]
  exact Fintype.card_congr (typeClassFiberEquiv w f σ y)

theorem typeClass_card_eq_fiber_mul (w : J → Ω) (f : Ω → Ξ)
    (y : WordTypeClass (f ∘ w)) :
    Fintype.card (WordTypeClass w) = Fintype.card (WordTypeClass (f ∘ w)) *
      Fintype.card {x : WordTypeClass w // typeClassMap w f x = y} := by
  calc
    _ = ∑ z : WordTypeClass (f ∘ w),
        Fintype.card {x : WordTypeClass w // typeClassMap w f x = z} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (typeClassMap w f)).symm
    _ = ∑ _z : WordTypeClass (f ∘ w),
        Fintype.card {x : WordTypeClass w // typeClassMap w f x = y} := by
      apply Finset.sum_congr rfl
      intro z _
      exact typeClass_fiber_card_eq w f z y
    _ = _ := by simp

/-- The exact multinomial cardinality identity, without division. -/
theorem typeClass_card_mul_factorials [Fintype Ω] (w : J → Ω) :
    Fintype.card (WordTypeClass w) * (∏ a, (wordCount w a).factorial) = (Fintype.card J).factorial := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (DomMulAct (Equiv.Perm J)) w
  have hstab : Fintype.card (MulAction.stabilizer (DomMulAct (Equiv.Perm J)) w) =
      ∏ a, (wordCount w a).factorial := by
    calc
      _ = Fintype.card {σ : Equiv.Perm J // w ∘ σ = w} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
      _ = _ := DomMulAct.stabilizer_card w
  have hgroup : Fintype.card (DomMulAct (Equiv.Perm J)) = (Fintype.card J).factorial := by
    rw [Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm]
  simpa only [hstab, hgroup] using h

/-- The uniform probability on an actual finite joint type class. -/
def typeClassWeight (w : J → Ω) (_x : WordTypeClass w) : ℝ :=
  (Fintype.card (WordTypeClass w) : ℝ)⁻¹

theorem typeClassWeight_nonneg (w : J → Ω) (x : WordTypeClass w) :
    0 ≤ typeClassWeight w x := by unfold typeClassWeight; positivity

@[simp] theorem sum_typeClassWeight (w : J → Ω) : ∑ x, typeClassWeight w x = 1 := by
  have hc : (Fintype.card (WordTypeClass w) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [typeClassWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

/-- Every projected marginal of the uniform type class is exactly uniform. -/
theorem finitePushforward_typeClassWeight (w : J → Ω) (f : Ω → Ξ) :
    finitePushforward (typeClassWeight w) (typeClassMap w f) = typeClassWeight (f ∘ w) := by
  funext y
  let F := Fintype.card {x : WordTypeClass w // typeClassMap w f x = y}
  have hcard : (Fintype.card (WordTypeClass w) : ℝ) =
      (Fintype.card (WordTypeClass (f ∘ w)) : ℝ) * (F : ℝ) := by
    exact_mod_cast typeClass_card_eq_fiber_mul w f y
  have hFpos : 0 < F := by
    apply Fintype.card_pos_iff.mpr
    obtain ⟨x, hx⟩ := typeClassMap_surjective w f y
    exact ⟨⟨x, hx⟩⟩
  have hF : (F : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hFpos)
  have hQ : (Fintype.card (WordTypeClass (f ∘ w)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (F : ℝ) * (Fintype.card (WordTypeClass w) : ℝ)⁻¹ := by
      simp only [finitePushforward, typeClassWeight, F, Fintype.card_subtype]
      rw [← Finset.sum_filter]
      simp
    _ = (Fintype.card (WordTypeClass (f ∘ w)) : ℝ)⁻¹ := by
      rw [hcard]
      field_simp
    _ = _ := rfl

theorem finiteEntropy_typeClassWeight (w : J → Ω) :
    finiteEntropy (typeClassWeight w) = Real.log (Fintype.card (WordTypeClass w)) := by
  have hc : (Fintype.card (WordTypeClass w) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [finiteEntropy, typeClassWeight, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp

#print axioms mem_wordTypeClass_iff_counts
#print axioms typeClass_card_mul_factorials
#print axioms finitePushforward_typeClassWeight

end

end EntropyConesInGraphHomomorphismProfiles
