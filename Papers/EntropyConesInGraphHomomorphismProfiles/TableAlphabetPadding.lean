import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteUniformTables
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Padding alphabets without changing a table's projected supports

The added letters are unused. The embedding keeps the actual finite row set
and all its projection-fiber cardinalities, including the empty projection.
-/

open scoped BigOperators Classical Topology
open Filter

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := 100000) paddingDecidableEq (β : Type*) : DecidableEq β := Classical.decEq β

/-- Coordinatewise injective relabeling of a tuple. -/
def mapTupleEmbedding {I : Type*} {α β : I → Type*} (e : ∀ i, α i ↪ β i) :
    (∀ i, α i) ↪ (∀ i, β i) where
  toFun x i := e i (x i)
  inj' := by
    intro x y h
    funext i
    exact (e i).injective (congrFun h i)

namespace QuasiUniformTable

variable {I : Type}

instance alphabetNonempty (T : QuasiUniformTable I) (i : I) : Nonempty (T.alphabet i) :=
  let r := T.rows_nonempty.choose
  ⟨r i⟩

/-- Relabel every alphabet injectively, permitting unused new letters. -/
def map (T : QuasiUniformTable I) {β : I → Type} [∀ i, Fintype (β i)]
    (e : ∀ i, T.alphabet i ↪ β i) : QuasiUniformTable I where
  alphabet := β
  alphabetFintype _ := inferInstance
  rows := T.rows.image (mapTupleEmbedding e)
  rows_nonempty := T.rows_nonempty.image _
  uniform_fibers := by
    intro A x hx y hy
    obtain ⟨rx, hrx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hrx
    obtain ⟨ry, hry, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hry
    rw [Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (mapTupleEmbedding e).injective,
      Finset.card_image_of_injective _ (mapTupleEmbedding e).injective]
    have hf (r s : ∀ i, T.alphabet i) :
        projectTuple A (mapTupleEmbedding e r) = projectTuple A (mapTupleEmbedding e s) ↔
          projectTuple A r = projectTuple A s :=
      (mapTupleEmbedding (fun i : A => e i.1)).injective.eq_iff
    simp only [hf]
    exact T.uniform_fibers A _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩) _
      (Finset.mem_image.mpr ⟨v, hv, rfl⟩)

theorem projectionSupport_map (T : QuasiUniformTable I) {β : I → Type}
    [∀ i, Fintype (β i)] (e : ∀ i, T.alphabet i ↪ β i) (A : Finset I) :
    (T.map e).projectionSupport A =
      (T.projectionSupport A).image (mapTupleEmbedding (fun i : A => e i.1)) := by
  simp only [projectionSupport, map, Finset.image_image]
  rfl

@[simp] theorem projectionSupport_map_card (T : QuasiUniformTable I) {β : I → Type}
    [∀ i, Fintype (β i)] (e : ∀ i, T.alphabet i ↪ β i) (A : Finset I) :
    ((T.map e).projectionSupport A).card = (T.projectionSupport A).card := by
  rw [projectionSupport_map]
  exact Finset.card_image_of_injective _ (mapTupleEmbedding _).injective

/-- Add enough unused letters to obtain the prescribed alphabet cardinalities. -/
def pad (T : QuasiUniformTable I) (n : I → ℕ) : QuasiUniformTable I :=
  T.map (fun i => (⟨Sum.inl, Sum.inl_injective⟩ :
    T.alphabet i ↪ T.alphabet i ⊕ Fin (n i - Fintype.card (T.alphabet i))))

theorem pad_alphabet_card (T : QuasiUniformTable I) (n : I → ℕ)
    (hn : ∀ i, Fintype.card (T.alphabet i) ≤ n i) (i : I) :
    Fintype.card ((T.pad n).alphabet i) = n i := by
  change Fintype.card (T.alphabet i ⊕ Fin (n i - Fintype.card (T.alphabet i))) = _
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le (hn i)]

@[simp] theorem projectionSupport_pad_card (T : QuasiUniformTable I) (n : I → ℕ)
    (A : Finset I) : ((T.pad n).projectionSupport A).card = (T.projectionSupport A).card :=
  projectionSupport_map_card T _ A

theorem projectionSupport_singleton_card_le (T : QuasiUniformTable I) (i : I) :
    (T.projectionSupport {i}).card ≤ Fintype.card (T.alphabet i) := by
  let e : (∀ j : ({i} : Finset I), T.alphabet j.1) → T.alphabet i := fun y => y ⟨i, by simp⟩
  have he : Function.Injective e := by
    intro x y h
    funext j
    have hj : j = (⟨i, by simp⟩ : ({i} : Finset I)) := by
      apply Subtype.ext
      exact Finset.mem_singleton.mp j.2
    subst j
    exact h
  calc
    _ = ((T.projectionSupport {i}).image e).card :=
      (Finset.card_image_of_injective _ he).symm
    _ ≤ _ := Finset.card_le_univ _

end QuasiUniformTable

/-- The logarithmic error introduced by rounding a positive alphabet size up
is uniformly bounded. -/
theorem log_natCeil_sub_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log (Nat.ceil x : ℝ) - Real.log x ∧
      Real.log (Nat.ceil x : ℝ) - Real.log x ≤ Real.log 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxc : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hcx : (Nat.ceil x : ℝ) ≤ 2 * x := by
    have hc := Nat.ceil_lt_add_one hx0.le
    linarith
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hx0 hxc)
  · have hh := Real.log_le_log (hx0.trans_le hxc) hcx
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hh
    linarith

/-- Exponentially enlarged alphabet sizes dominate the original integer size. -/
theorem le_natCeil_mul_exp {m : ℕ} {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    m ≤ Nat.ceil ((m : ℝ) * Real.exp (t * b)) := by
  apply Nat.cast_le.mp (show (m : ℝ) ≤ (Nat.ceil ((m : ℝ) * Real.exp (t * b)) : ℝ) from ?_)
  calc
    (m : ℝ) ≤ (m : ℝ) * Real.exp (t * b) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) (Real.one_le_exp_iff.mpr (mul_nonneg ht hb))
    _ ≤ _ := Nat.le_ceil _

/-- Rounding the exponential padding contributes no additional normalized
logarithmic error at a diverging scale. -/
theorem tendsto_log_natCeil_mul_exp_div {m : ℕ → ℕ} {L : ℕ → ℝ} {a b : ℝ}
    (hm : ∀ n, 0 < m n) (hL : ∀ n, 0 < L n) (hLtop : Tendsto L atTop atTop)
    (hb : 0 ≤ b)
    (hmL : Tendsto (fun n => Real.log (m n : ℝ) / L n) atTop (𝓝 a)) :
    Tendsto (fun n => Real.log (Nat.ceil ((m n : ℝ) * Real.exp (L n * b)) : ℝ) / L n)
      atTop (𝓝 (a + b)) := by
  let x (n : ℕ) := (m n : ℝ) * Real.exp (L n * b)
  have hx (n : ℕ) : 1 ≤ x n := by
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm n
    exact hm1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg (hL n).le hb)))
  have he : Tendsto (fun n => (Real.log (Nat.ceil (x n) : ℝ) - Real.log (x n)) / L n)
      atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      exact div_nonneg (log_natCeil_sub_log_bounds (hx n)).1 (hL n).le
    · intro n
      exact div_le_div_of_nonneg_right (log_natCeil_sub_log_bounds (hx n)).2 (hL n).le
    · exact tendsto_const_nhds.div_atTop hLtop
  have hf (n : ℕ) : Real.log (x n) / L n = Real.log (m n : ℝ) / L n + b := by
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (hm n).ne'
    dsimp only [x]
    rw [Real.log_mul hm0 (Real.exp_ne_zero _), Real.log_exp, add_div]
    rw [mul_div_cancel_left₀ _ (hL n).ne']
  have hh := he.add (hmL.add_const b)
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [] with n
  rw [← hf, ← add_div, sub_add_cancel]
#print axioms QuasiUniformTable.pad
#print axioms QuasiUniformTable.projectionSupport_pad_card

end

end EntropyConesInGraphHomomorphismProfiles



