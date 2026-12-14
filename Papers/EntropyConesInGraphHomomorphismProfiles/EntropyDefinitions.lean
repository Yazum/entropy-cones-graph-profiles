import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyLinearCoordinates
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Finite Shannon entropy and the almost-entropic cone

Real finite probability weights may vanish. Marginals below are actual finite
pushforwards, and logarithms are natural logarithms. No entropy-cone input is
assumed in this foundational file.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

/-- Shannon entropy of finite real weights, with the usual value at zero. -/
def finiteEntropy (w : Ω → ℝ) : ℝ := ∑ x, Real.negMulLog (w x)

/-- The actual pushforward of a finite weight by an observation. -/
def finitePushforward (w : Ω → ℝ) (X : Ω → Ξ) (y : Ξ) : ℝ :=
  ∑ x, if X x = y then w x else 0

@[simp] theorem sum_finitePushforward (w : Ω → ℝ) (X : Ω → Ξ) :
    ∑ y, finitePushforward w X y = ∑ x, w x := by
  simp only [finitePushforward]
  rw [Finset.sum_comm]
  simp

omit [Fintype Ξ] in
theorem finitePushforward_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (y : Ξ) : 0 ≤ finitePushforward w X y := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> simp_all

theorem probabilityWeight_le_one {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (x : Ω) : w x ≤ 1 := by
  rw [← hwsum]
  exact Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ x)

theorem finiteEntropy_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) : 0 ≤ finiteEntropy w := by
  exact Finset.sum_nonneg fun x _ =>
    Real.negMulLog_nonneg (hw x) (probabilityWeight_le_one hw hwsum x)

@[simp] theorem finiteEntropy_zero : finiteEntropy (fun _ : Ω => 0) = 0 := by
  simp [finiteEntropy]

theorem continuous_finiteEntropy : Continuous (finiteEntropy : (Ω → ℝ) → ℝ) := by
  unfold finiteEntropy
  fun_prop

/-- Independent finite laws add Shannon entropy, retaining zero weights. -/
theorem finiteEntropy_prod (w : Ω → ℝ) (v : Ξ → ℝ)
    (hwsum : ∑ x, w x = 1) (hvsum : ∑ y, v y = 1) :
    finiteEntropy (fun z : Ω × Ξ => w z.1 * v z.2) =
      finiteEntropy w + finiteEntropy v := by
  simp only [finiteEntropy, Fintype.sum_prod_type, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hwsum, hvsum,
    one_mul]

/-- Restriction of a tuple to a finite coordinate set. -/
def restrictObservation {α : I → Type*} (X : Ω → ∀ i, α i)
    (A : Finset I) (x : Ω) : ∀ i : A, α i.1 := fun i => X x i.1

/-- The true marginal law on a finite set of coordinates. -/
def marginalWeight {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) :
    (∀ i : A, α i.1) → ℝ := finitePushforward w (restrictObservation X A)

/-- All subset entropies of a finite collection of finite-valued variables. -/
def entropyVector {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) : ℝ :=
  finiteEntropy (marginalWeight w X A)

@[simp] theorem sum_marginalWeight {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) :
    ∑ y, marginalWeight w X A y = ∑ x, w x :=
  sum_finitePushforward w _

theorem marginalWeight_nonneg {α : I → Type*} [∀ i, Fintype (α i)]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i)
    (A : Finset I) (y : ∀ i : A, α i.1) : 0 ≤ marginalWeight w X A y :=
  finitePushforward_nonneg hw _ y

theorem entropyVector_nonneg {α : I → Type*} [∀ i, Fintype (α i)]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1)
    (X : Ω → ∀ i, α i) (A : Finset I) : 0 ≤ entropyVector w X A :=
  finiteEntropy_nonneg (marginalWeight_nonneg hw X A) (by simpa using hwsum)

@[simp] theorem entropyVector_empty {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (hwsum : ∑ x, w x = 1) (X : Ω → ∀ i, α i) :
    entropyVector w X ∅ = 0 := by
  have hmass (y : ∀ i : (∅ : Finset I), α i.1) : marginalWeight w X ∅ y = 1 := by
    have hy : y = default := Subsingleton.elim _ _
    subst y
    simpa only [← sum_marginalWeight w X ∅, Fintype.sum_unique] using hwsum
  simp [entropyVector, finiteEntropy, hmass]

/-- Exact finite entropy vectors. All sample spaces and alphabets here are
small finite types; this imposes no finite alphabet-size bound. -/
def EntropicVectors (I : Type) : Set (Finset I → ℝ) :=
  {h | ∃ (Ω : Type) (_ : Fintype Ω) (α : I → Type) (_ : ∀ i, Fintype (α i))
      (w : Ω → ℝ) (X : Ω → ∀ i, α i),
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧ h = entropyVector w X}

/-- The manuscript's definition: the closed conic hull of exact finite
entropy vectors. Equality with their plain closure is a separate theorem. -/
def almostEntropicCone (I : Type) : ProperCone ℝ (Finset I → ℝ) :=
  Submodule.closure (PointedCone.hull ℝ (EntropicVectors I))

@[simp] theorem coe_almostEntropicCone (I : Type) :
    (almostEntropicCone I : Set (Finset I → ℝ)) =
      closure (PointedCone.hull ℝ (EntropicVectors I) : Set (Finset I → ℝ)) := rfl

theorem entropicVectors_subset_almostEntropicCone (I : Type) :
    EntropicVectors I ⊆ almostEntropicCone I :=
  fun _ hh => subset_closure (PointedCone.subset_hull hh)

theorem entropic_empty {I : Type} {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I) :
    h ∅ = 0 := by
  obtain ⟨Ω, hΩ, α, hα, w, X, _hw, hwsum, rfl⟩ := hh
  exact entropyVector_empty w hwsum X

theorem entropic_nonneg {I : Type} {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I)
    (A : Finset I) : 0 ≤ h A := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  exact entropyVector_nonneg hw hwsum X A

theorem almostEntropic_empty {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) : h ∅ = 0 := by
  apply closure_minimal ?_ (isClosed_eq (continuous_apply ∅) continuous_const) hh
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact entropic_empty hx
  | zero => rfl
  | add x y _ _ hx hy =>
    change x ∅ = 0 at hx
    change y ∅ = 0 at hy
    change x ∅ + y ∅ = 0
    rw [hx, hy, add_zero]
  | smul a x _ hx =>
    change x ∅ = 0 at hx
    change (a : ℝ) * x ∅ = 0
    rw [hx, mul_zero]

theorem almostEntropic_nonneg {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (A : Finset I) : 0 ≤ h A := by
  apply closure_minimal ?_ (isClosed_le continuous_const (continuous_apply A)) hh
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact entropic_nonneg hx A
  | zero => exact (le_rfl : (0 : ℝ) ≤ 0)
  | add x y _ _ hx hy =>
    change 0 ≤ x A at hx
    change 0 ≤ y A at hy
    exact add_nonneg hx hy
  | smul a x _ hx =>
    change 0 ≤ x A at hx
    exact mul_nonneg a.property hx

@[simp] theorem zero_mem_almostEntropicCone (I : Type) :
    (0 : Finset I → ℝ) ∈ almostEntropicCone I := (almostEntropicCone I).zero_mem

theorem almostEntropicCone_add {I : Type} {h g : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) (hg : g ∈ almostEntropicCone I) :
    h + g ∈ almostEntropicCone I := (almostEntropicCone I).add_mem hh hg

theorem almostEntropicCone_smul {I : Type} {h : Finset I → ℝ} {c : ℝ}
    (hh : h ∈ almostEntropicCone I) (hc : 0 ≤ c) :
    c • h ∈ almostEntropicCone I := (almostEntropicCone I).smul_mem hh hc

theorem almostEntropicCone_isClosed (I : Type) :
    IsClosed (almostEntropicCone I : Set (Finset I → ℝ)) := (almostEntropicCone I).isClosed

theorem almostEntropicCone_convex (I : Type) :
    Convex ℝ (almostEntropicCone I : Set (Finset I → ℝ)) := (almostEntropicCone I).convex

theorem entropyVector_mem_entropic {Ω I : Type} [Fintype Ω]
    {α : I → Type} [∀ i, Fintype (α i)] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1) (X : Ω → ∀ i, α i) :
    entropyVector w X ∈ EntropicVectors I :=
  ⟨Ω, inferInstance, α, fun _ => inferInstance, w, X, hw, hwsum, rfl⟩

theorem zero_mem_entropicVectors (I : Type) :
    (0 : Finset I → ℝ) ∈ EntropicVectors I := by
  refine ⟨PUnit, inferInstance, (fun _ => PUnit), (fun _ => inferInstance),
    (fun _ => 1), (fun _ _ => PUnit.unit), (fun _ => zero_le_one), by simp, ?_⟩
  funext A
  simp [entropyVector, marginalWeight, finitePushforward, finiteEntropy]

theorem finiteEntropy_equiv (e : Ω ≃ Ξ) (w : Ξ → ℝ) :
    finiteEntropy (fun x => w (e x)) = finiteEntropy w := by
  exact e.sum_comp (fun y => Real.negMulLog (w y))

/-- Independent observations have the product of their actual marginal laws. -/
theorem marginalWeight_prod {α β : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (w : Ω → ℝ) (v : Ξ → ℝ) (X : Ω → ∀ i, α i) (Y : Ξ → ∀ i, β i)
    (A : Finset I) (z : ∀ i : A, α i.1 × β i.1) :
    marginalWeight (fun q : Ω × Ξ => w q.1 * v q.2)
      (fun q i => (X q.1 i, Y q.2 i)) A z =
      marginalWeight w X A (fun i => (z i).1) *
        marginalWeight v Y A (fun i => (z i).2) := by
  simp only [marginalWeight, finitePushforward, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have heq : restrictObservation (fun q i => (X q.1 i, Y q.2 i)) A (x, y) = z ↔
      restrictObservation X A x = (fun i => (z i).1) ∧
        restrictObservation Y A y = (fun i => (z i).2) := by
    constructor
    · intro h
      constructor
      · funext i
        exact congrArg Prod.fst (congrFun h i)
      · funext i
        exact congrArg Prod.snd (congrFun h i)
    · rintro ⟨hx, hy⟩
      funext i
      exact Prod.ext (congrFun hx i) (congrFun hy i)
  simp only [heq]
  split_ifs <;> simp_all

/-- Coordinatewise independent concatenation adds every subset entropy. -/
theorem entropyVector_prod {α β : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (w : Ω → ℝ) (v : Ξ → ℝ) (hwsum : ∑ x, w x = 1) (hvsum : ∑ y, v y = 1)
    (X : Ω → ∀ i, α i) (Y : Ξ → ∀ i, β i) (A : Finset I) :
    entropyVector (fun q : Ω × Ξ => w q.1 * v q.2)
      (fun q i => (X q.1 i, Y q.2 i)) A = entropyVector w X A + entropyVector v Y A := by
  let e : (∀ i : A, α i.1 × β i.1) ≃ (∀ i : A, α i.1) × (∀ i : A, β i.1) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change finiteEntropy _ = finiteEntropy _ + finiteEntropy _
  have heq : marginalWeight (fun q : Ω × Ξ => w q.1 * v q.2)
      (fun q i => (X q.1 i, Y q.2 i)) A =
      fun z => marginalWeight w X A (e z).1 * marginalWeight v Y A (e z).2 := by
    funext z
    exact marginalWeight_prod w v X Y A z
  rw [heq]
  exact (finiteEntropy_equiv e (fun z =>
    marginalWeight w X A z.1 * marginalWeight v Y A z.2)).trans
    (finiteEntropy_prod _ _ (by simpa using hwsum) (by simpa using hvsum))

theorem entropicVectors_add {I : Type} {h g : Finset I → ℝ}
    (hh : h ∈ EntropicVectors I) (hg : g ∈ EntropicVectors I) :
    h + g ∈ EntropicVectors I := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, hwsum, rfl⟩ := hh
  obtain ⟨Ξ, hΞ, β, hβ, v, Y, hv, hvsum, rfl⟩ := hg
  refine ⟨Ω × Ξ, inferInstance, (fun i => α i × β i), (fun _ => inferInstance),
    (fun q => w q.1 * v q.2), (fun q i => (X q.1 i, Y q.2 i)),
    (fun q => mul_nonneg (hw q.1) (hv q.2)), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hvsum, mul_one, hwsum]
  · funext A
    exact (entropyVector_prod w v hwsum hvsum X Y A).symm

/-- The finite pushforward preserves all expectations. -/
theorem finitePushforward_expectation (w : Ω → ℝ) (X : Ω → Ξ) (f : Ξ → ℝ) :
    ∑ y, finitePushforward w X y * f y = ∑ x, w x * f (X x) := by
  simp only [finitePushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem finitePushforward_comp {Z : Type*} [Fintype Z]
    (w : Ω → ℝ) (X : Ω → Ξ) (Y : Ξ → Z) :
    finitePushforward (finitePushforward w X) Y = finitePushforward w (Y ∘ X) := by
  funext z
  calc
    _ = ∑ y, finitePushforward w X y * (if Y y = z then 1 else 0) := by
      simp only [finitePushforward, mul_ite, mul_one, mul_zero]
    _ = ∑ x, w x * (if Y (X x) = z then 1 else 0) :=
      finitePushforward_expectation w X _
    _ = _ := by
      simp only [finitePushforward, Function.comp_apply, mul_ite, mul_one, mul_zero]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Y (X x) = z <;> simp [hx]

omit [Fintype Ξ] in
theorem le_finitePushforward {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (x : Ω) : w x ≤ finitePushforward w X (X x) := by
  calc
    w x = (if X x = X x then w x else 0) := by simp
    _ ≤ ∑ y, if X y = X x then w y else 0 :=
      Finset.single_le_sum (f := fun y => if X y = X x then w y else 0)
        (fun y _ => by dsimp only; split_ifs <;> simp_all) (Finset.mem_univ x)

theorem finiteEntropy_pushforward_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) : finiteEntropy (finitePushforward w X) ≤ finiteEntropy w := by
  calc
    _ = ∑ y, finitePushforward w X y * (-Real.log (finitePushforward w X y)) := by
      simp only [finiteEntropy, Real.negMulLog, mul_neg, neg_mul]
    _ = ∑ x, w x * (-Real.log (finitePushforward w X (X x))) :=
      finitePushforward_expectation w X _
    _ ≤ ∑ x, Real.negMulLog (w x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hzero : w x = 0
      · simp [hzero]
      have hpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hzero)
      calc
        _ ≤ w x * (-Real.log (w x)) :=
          mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hpos
            (le_finitePushforward hw X x))) (hw x)
        _ = _ := by simp only [Real.negMulLog, mul_neg, neg_mul]

theorem marginalWeight_subset {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A B : Finset I) (hAB : A ⊆ B) :
    finitePushforward (marginalWeight w X B)
      (fun (y : ∀ i : B, α i.1) (j : A) => y ⟨j.1, hAB j.2⟩) =
      marginalWeight w X A := by
  simp only [marginalWeight, finitePushforward_comp]
  rfl

theorem entropyVector_mono {α : I → Type*} [∀ i, Fintype (α i)]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i)
    {A B : Finset I} (hAB : A ⊆ B) : entropyVector w X A ≤ entropyVector w X B := by
  unfold entropyVector
  rw [← marginalWeight_subset w X A B hAB]
  exact finiteEntropy_pushforward_le (marginalWeight_nonneg hw X B) _

theorem entropic_mono {I : Type} {h : Finset I → ℝ} (hh : h ∈ EntropicVectors I)
    {A B : Finset I} (hAB : A ⊆ B) : h A ≤ h B := by
  obtain ⟨Ω, hΩ, α, hα, w, X, hw, _hwsum, rfl⟩ := hh
  exact entropyVector_mono hw X hAB

theorem almostEntropic_mono {I : Type} {h : Finset I → ℝ}
    (hh : h ∈ almostEntropicCone I) {A B : Finset I} (hAB : A ⊆ B) : h A ≤ h B := by
  apply closure_minimal ?_ (isClosed_le (continuous_apply A) (continuous_apply B)) hh
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact entropic_mono hx hAB
  | zero => exact (le_rfl : (0 : ℝ) ≤ 0)
  | add x y _ _ hx hy =>
    change x A ≤ x B at hx
    change y A ≤ y B at hy
    exact add_le_add hx hy
  | smul a x _ hx =>
    change x A ≤ x B at hx
    exact mul_le_mul_of_nonneg_left hx a.property

#print axioms entropyVector_prod
#print axioms entropicVectors_add
#print axioms almostEntropic_empty
#print axioms almostEntropic_nonneg
#print axioms almostEntropic_mono

end

end EntropyConesInGraphHomomorphismProfiles
