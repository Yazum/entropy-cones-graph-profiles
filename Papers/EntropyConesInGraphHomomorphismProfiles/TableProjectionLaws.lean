import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteUniformTables
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteLaws

/-! # The uniform law on the actual rows of a quasi-uniform table -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace QuasiUniformTable

noncomputable section

local instance (priority := 100000) projectionDecidableEq (β : Type*) : DecidableEq β := Classical.decEq β

variable {I : Type}

instance rowsNonempty (T : QuasiUniformTable I) : Nonempty T.rows :=
  ⟨⟨T.rows_nonempty.choose, T.rows_nonempty.choose_spec⟩⟩

instance projectionSupportNonempty (T : QuasiUniformTable I) (A : Finset I) :
    Nonempty (T.projectionSupport A) :=
  ⟨⟨(T.projectionSupport_nonempty A).choose, (T.projectionSupport_nonempty A).choose_spec⟩⟩

/-- Projection into the actual nonempty support. -/
def rowProjection (T : QuasiUniformTable I) (A : Finset I) (r : T.rows) :
    T.projectionSupport A :=
  ⟨projectTuple A r.1, Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩⟩

theorem rowProjection_surjective (T : QuasiUniformTable I) (A : Finset I) :
    Function.Surjective (T.rowProjection A) := by
  intro y
  obtain ⟨r, hr, hy⟩ := Finset.mem_image.mp y.2
  exact ⟨⟨r, hr⟩, Subtype.ext hy⟩

def rowProjectionFiberEquiv (T : QuasiUniformTable I) (A : Finset I)
    (y : T.projectionSupport A) :
    {r : T.rows // T.rowProjection A r = y} ≃
      ↥(T.rows.filter fun r => projectTuple A r = y.1) where
  toFun r := ⟨r.1.1, Finset.mem_filter.mpr ⟨r.1.2, congrArg Subtype.val r.2⟩⟩
  invFun r := ⟨⟨r.1, (Finset.mem_filter.mp r.2).1⟩,
    Subtype.ext (Finset.mem_filter.mp r.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowProjection_fiber_card (T : QuasiUniformTable I) (A : Finset I)
    (y : T.projectionSupport A) :
    Fintype.card {r : T.rows // T.rowProjection A r = y} =
      (T.rows.filter fun r => projectTuple A r = y.1).card := by
  rw [Fintype.card_congr (T.rowProjectionFiberEquiv A y), Fintype.card_coe]

theorem rowProjection_fiber_card_eq (T : QuasiUniformTable I) (A : Finset I)
    (y z : T.projectionSupport A) :
    Fintype.card {r : T.rows // T.rowProjection A r = y} =
      Fintype.card {r : T.rows // T.rowProjection A r = z} := by
  rw [rowProjection_fiber_card, rowProjection_fiber_card]
  exact T.uniform_fibers A y.1 y.2 z.1 z.2

theorem rows_card_eq_projection_mul_fiber (T : QuasiUniformTable I) (A : Finset I)
    (y : T.projectionSupport A) :
    Fintype.card T.rows = Fintype.card (T.projectionSupport A) *
      Fintype.card {r : T.rows // T.rowProjection A r = y} := by
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv (T.rowProjection A))
  simp only [Fintype.card_sigma] at hh
  rw [← hh]
  simp_rw [T.rowProjection_fiber_card_eq A _ y]
  simp

/-- The literal uniform joint row law has a uniform law on every projected
support. Thus equal fibers imply the probabilistic formulation in lem:table. -/
theorem rowProjection_uniform (T : QuasiUniformTable I) (A : Finset I) :
    finitePushforward (uniformFiniteWeight T.rows) (T.rowProjection A) =
      uniformFiniteWeight (T.projectionSupport A) := by
  funext y
  rw [finitePushforward_uniform]
  have hc : (Fintype.card {r : T.rows // T.rowProjection A r = y} : ℝ) ≠ 0 := by
    obtain ⟨r, hr⟩ := T.rowProjection_surjective A y
    letI : Nonempty {r : T.rows // T.rowProjection A r = y} := ⟨⟨r, hr⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rows_card_eq_projection_mul_fiber T A y, Nat.cast_mul]
  unfold finiteFiberCount uniformFiniteWeight
  rw [mul_comm (Fintype.card (T.projectionSupport A) : ℝ), div_mul_eq_div_div, div_self hc]

#print axioms rowProjection_uniform

end
end QuasiUniformTable
end EntropyConesInGraphHomomorphismProfiles

