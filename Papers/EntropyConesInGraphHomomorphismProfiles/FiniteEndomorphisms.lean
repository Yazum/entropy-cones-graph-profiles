import Papers.EntropyConesInGraphHomomorphismProfiles.GraphCore
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite endomorphisms and proper retractions

This supplies the first deterministic reduction in the counting proof of
Lemma `lem:rigid`: a noninjective endomorphism has a positive idempotent power
with proper image.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

variable {V : Type*}

private theorem periodic_after_collision (f : V → V) (x : V) {i j N : ℕ}
    (hij : i < j) (hiN : i ≤ N) (heq : f^[i] x = f^[j] x) :
    f^[N] x ∈ Function.periodicPts f := by
  have hp : Function.IsPeriodicPt f (j - i) (f^[i] x) := by
    change f^[j - i] (f^[i] x) = f^[i] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  refine Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hij) ?_
  have h := hp.apply_iterate (N - i)
  simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel hiN] using h

/-- Every orbit has reached its periodic part after at most the order of the type. -/
theorem iterate_card_mem_periodicPts [Fintype V] (f : V → V) (x : V) :
    f^[Fintype.card V] x ∈ Function.periodicPts f := by
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) => f^[i.val] x) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact periodic_after_collision f x hlt (by omega) heq
  · exact periodic_after_collision f x hlt (by omega) heq.symm

/-- The factorial power of any map on a finite set is idempotent. -/
theorem iterate_factorial_idempotent [Fintype V] (f : V → V) :
    ∀ x, f^[(Nat.factorial (Fintype.card V))] (f^[(Nat.factorial (Fintype.card V))] x) =
      f^[(Nat.factorial (Fintype.card V))] x := by
  intro x
  have hp := iterate_card_mem_periodicPts f x
  have hp' : f^[(Nat.factorial (Fintype.card V))] x ∈ Function.periodicPts f := by
    obtain ⟨r, hr, hper⟩ := hp
    refine Function.mk_mem_periodicPts hr ?_
    have h := hper.apply_iterate ((Nat.factorial (Fintype.card V)) - Fintype.card V)
    simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.self_le_factorial _)] using h
  exact Function.isPeriodicPt_factorial_card_of_mem_periodicPts hp'

/-- A genuine graph endomorphism whose underlying map is the indicated iterate. -/
def iterateEndomorphism {H : SimpleGraph V} (f : H →g H) (n : ℕ) : H →g H where
  toFun := f^[n]
  map_rel' := by
    intro u v huv
    induction n with
    | zero => exact huv
    | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using f.map_adj ih

@[simp] theorem iterateEndomorphism_apply {H : SimpleGraph V} (f : H →g H)
    (n : ℕ) (x : V) : iterateEndomorphism f n x = f^[n] x := rfl

/-- A proper retraction is an actual endomorphism, not merely a chosen vertex map. -/
structure ProperRetraction (H : SimpleGraph V) where
  map : H →g H
  idempotent : ∀ x, map (map x) = map x
  proper : ¬Function.Surjective map

/-- The positive factorial power yields a proper retraction from any noninjective
endomorphism. -/
theorem exists_properRetraction_of_not_injective [Fintype V]
    {H : SimpleGraph V} (f : H →g H) (hf : ¬Function.Injective f) :
    ∃ r : ProperRetraction H, ∃ n > 0, (r.map : V → V) = f^[n] := by
  let r := iterateEndomorphism f (Nat.factorial (Fintype.card V))
  have hr : ∀ x, r (r x) = r x := iterate_factorial_idempotent f
  have hrne : r ≠ SimpleGraph.Hom.id := by
    intro heq
    apply hf
    apply Function.injective_iff_iterate_factorial_card_eq_id.mpr
    exact congrArg (fun g : H →g H => (g : V → V)) heq
  have hrs : ¬Function.Surjective r := by
    intro hs
    apply hrne
    ext x
    obtain ⟨y, rfl⟩ := hs x
    exact hr y
  exact ⟨⟨r, hr, hrs⟩, (Nat.factorial (Fintype.card V)), Nat.factorial_pos _, rfl⟩

/-- The image of an idempotent endomorphism is pointwise fixed. -/
theorem ProperRetraction.fixed_on_range {H : SimpleGraph V}
    (r : ProperRetraction H) {x : V} (hx : x ∈ Set.range r.map) : r.map x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact r.idempotent y

def ProperRetraction.toImage {H : SimpleGraph V} (r : ProperRetraction H) :
    H →g H.induce (Set.range r.map) where
  toFun x := ⟨r.map x, ⟨x, rfl⟩⟩
  map_rel' := r.map.map_rel'

theorem ProperRetraction.range_ne_univ {H : SimpleGraph V} (r : ProperRetraction H) :
    Set.range r.map ≠ Set.univ := by
  intro h
  exact r.proper (Set.range_eq_univ.mp h)

/-- On a finite graph, an injective endomorphism is an automorphism. Its inverse
preserves edges because it is a positive iterate of the same homomorphism. -/
noncomputable def automorphismOfInjectiveEndomorphism [Fintype V]
    {H : SimpleGraph V} (f : H →g H) (hf : Function.Injective f) : H ≃g H where
  toEquiv := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  map_rel_iff' := by
    intro u v
    change H.Adj (f u) (f v) ↔ H.Adj u v
    constructor
    · intro huv
      have hn : f^[(Nat.factorial (Fintype.card V))] = id :=
        Function.injective_iff_iterate_factorial_card_eq_id.mp hf
      have hleft : ∀ x, f^[(Nat.factorial (Fintype.card V)) - 1] (f x) = x := by
        intro x
        rw [← Function.iterate_succ_apply,
          show ((Nat.factorial (Fintype.card V)) - 1).succ = Nat.factorial (Fintype.card V) by
            have := Nat.factorial_pos (Fintype.card V)
            omega]
        exact congrFun hn x
      have h := (iterateEndomorphism f ((Nat.factorial (Fintype.card V)) - 1)).map_adj huv
      simpa only [iterateEndomorphism_apply, hleft] using h
    · exact f.map_adj

@[simp] theorem automorphismOfInjectiveEndomorphism_toHom [Fintype V]
    {H : SimpleGraph V} (f : H →g H) (hf : Function.Injective f) :
    (automorphismOfInjectiveEndomorphism f hf).toHom = f := rfl

/-- The exact deterministic reduction used before the two random-graph union bounds. -/
theorem endomorphismRigid_of_no_properRetractions_of_no_automorphisms [Fintype V]
    (H : SimpleGraph V) (hret : IsEmpty (ProperRetraction H))
    (hauto : ∀ e : H ≃g H, e = SimpleGraph.Iso.refl) : EndomorphismRigid H := by
  intro f
  by_cases hf : Function.Injective f
  · have he := hauto (automorphismOfInjectiveEndomorphism f hf)
    exact congrArg SimpleGraph.Iso.toHom he
  · obtain ⟨r, _⟩ := exists_properRetraction_of_not_injective f hf
    exact (hret.false r).elim

end EntropyConesInGraphHomomorphismProfiles

