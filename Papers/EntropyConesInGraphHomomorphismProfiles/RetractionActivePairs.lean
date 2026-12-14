import Papers.EntropyConesInGraphHomomorphismProfiles.RetractionFiberCombinatorics

/-!
# Counting active image pairs of a retraction

Every nonsingleton vertex fiber and every different image vertex determine an
image pair with at least two potential preimage edges. Recording one endpoint
counts each such unordered image pair at most twice.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {V : Type*} [Fintype V]

abbrev ActivePair (f : V → V) (hf : ∀ x, f (f x) = f x) :=
  {e : FixedPair f // ¬e.val.IsDiag ∧
    2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = e}}

theorem exists_other_vertex_in_large_fiber (f : V → V) (r : LargeVertexFiber f) :
    ∃ x : V, f x = r.val.val ∧ x ≠ r.val.val := by
  have hc : 1 < Fintype.card (VertexFiber f r.val) := by
    simpa only [Nat.card_eq_fintype_card] using r.property
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hc ⟨r.val.val, r.val.property⟩
  exact ⟨x.val, x.property, fun h => hx (Subtype.ext h)⟩

def fixedVertexPair (f : V → V) (r s : FixedVertex f) : FixedPair f :=
  ⟨s(r.val, s.val), by change s(f r.val, f s.val) = s(r.val, s.val); rw [r.property, s.property]⟩

theorem large_vertex_pair_active (f : V → V) (hf : ∀ x, f (f x) = f x)
    (r : LargeVertexFiber f) (s : FixedVertex f) (hrs : r.val ≠ s) :
    ¬(fixedVertexPair f r.val s).val.IsDiag ∧
      2 ≤ Nat.card {x : EdgeCoordinate V // pairFiberMap f hf x = fixedVertexPair f r.val s} := by
  have hrs' : r.val.val ≠ s.val := fun h => hrs (Subtype.ext h)
  have he : ¬(fixedVertexPair f r.val s).val.IsDiag := hrs'
  refine ⟨he, ?_⟩
  obtain ⟨x, hx, hxr⟩ := exists_other_vertex_in_large_fiber f r
  have hxs : x ≠ s.val := by
    intro h
    apply hrs'
    rw [← hx, h, s.property]
  let t : {a : EdgeCoordinate V // pairFiberMap f hf a = fixedVertexPair f r.val s} :=
    ⟨⟨s(x, s.val), hxs⟩, Subtype.ext (by
      change s(f x, f s.val) = s(r.val.val, s.val)
      rw [hx, s.property])⟩
  have ht : t ≠ pairRoot f hf (fixedVertexPair f r.val s) he := by
    intro h
    have hh : s(x, s.val) = s(r.val.val, s.val) :=
      congrArg (fun a => a.val.val) h
    rcases Sym2.eq_iff.mp hh with h | h
    · exact hxr h.1
    · exact hrs' h.2.symm
  letI : Nontrivial
      {a : EdgeCoordinate V // pairFiberMap f hf a = fixedVertexPair f r.val s} :=
    ⟨⟨t, pairRoot f hf _ he, ht⟩⟩
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.one_lt_card (α := {a : EdgeCoordinate V //
      pairFiberMap f hf a = fixedVertexPair f r.val s}))

def activeVertexPair (f : V → V) (hf : ∀ x, f (f x) = f x)
    (r : LargeVertexFiber f) (s : FixedVertex f) (hrs : r.val ≠ s) : ActivePair f hf :=
  ⟨fixedVertexPair f r.val s, large_vertex_pair_active f hf r s hrs⟩

abbrev DirectedActivePair (f : V → V) :=
  Σ r : LargeVertexFiber f, {s : FixedVertex f // r.val ≠ s}

def directedActivePairCode (f : V → V) (hf : ∀ x, f (f x) = f x) :
    DirectedActivePair f → (Σ e : ActivePair f hf, {v : V // v ∈ e.val.val})
  | ⟨r, s⟩ => ⟨activeVertexPair f hf r s.val s.property,
      ⟨r.val.val, Sym2.mem_mk_left _ _⟩⟩

theorem directedActivePairCode_injective (f : V → V) (hf : ∀ x, f (f x) = f x) :
    Function.Injective (directedActivePairCode f hf) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  have hrval : r.val.val = r'.val.val :=
    congrArg (fun p : Σ e : ActivePair f hf, {v : V // v ∈ e.val.val} => p.2.val) h
  have hr : r = r' := Subtype.ext (Subtype.ext hrval)
  subst r'
  have he : s(r.val.val, s.val.val) = s(r.val.val, s'.val.val) :=
    congrArg (fun p : Σ e : ActivePair f hf, {v : V // v ∈ e.val.val} => p.1.val.val) h
  have hss : s.val.val = s'.val.val := by
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact h.2.trans h.1
  have hs : s = s' := Subtype.ext (Subtype.ext hss)
  cases hs
  rfl

theorem card_distinct_fixedVertex (f : V → V) (r : FixedVertex f) :
    Nat.card {s : FixedVertex f // r ≠ s} = Nat.card (FixedVertex f) - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq', ← Nat.card_eq_fintype_card]

theorem card_directedActivePair (f : V → V) :
    Nat.card (DirectedActivePair f) =
      Nat.card (LargeVertexFiber f) * (Nat.card (FixedVertex f) - 1) := by
  rw [Nat.card_sigma]
  simp only [card_distinct_fixedVertex, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card]

theorem card_activePair_endpoints (f : V → V) (hf : ∀ x, f (f x) = f x)
    (e : ActivePair f hf) : Nat.card {v : V // v ∈ e.val.val} = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : Finset.univ.filter (fun v => v ∈ e.val.val) = e.val.val.toFinset := by
    ext v
    simp
  rw [heq, Sym2.card_toFinset_of_not_isDiag _ e.property.1]

/-- The source's bound `u(s-1) ≤ 2C`, where `C` is the number of nondiagonal
image-pair fibers of size at least two. -/
theorem large_fibers_mul_fixed_sub_one_le_twice_active
    (f : V → V) (hf : ∀ x, f (f x) = f x) :
    Nat.card (LargeVertexFiber f) * (Nat.card (FixedVertex f) - 1) ≤
      2 * Nat.card (ActivePair f hf) := by
  have h := Nat.card_le_card_of_injective
    (directedActivePairCode f hf) (directedActivePairCode_injective f hf)
  rw [card_directedActivePair, Nat.card_sigma] at h
  simpa only [card_activePair_endpoints, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.mul_comm] using h

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

