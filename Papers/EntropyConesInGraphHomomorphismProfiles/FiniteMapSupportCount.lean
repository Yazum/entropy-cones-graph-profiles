import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteEndomorphisms

/-!
# Counting finite maps with prescribed moved-set size

The moved vertices and their images can be recorded by two length-`a` lists.
This gives the source's bound `n^(2a)`, without any retraction assumptions.
-/

open scoped Classical

namespace EntropyConesInGraphHomomorphismProfiles

variable {V : Type*}

noncomputable def movedCount (f : V → V) : ℕ := Nat.card {v : V // f v ≠ v}
abbrev MapsMoving (V : Type*) (a : ℕ) := {f : V → V // movedCount f = a}

noncomputable def movedEnumeration [Fintype V] {a : ℕ} (f : MapsMoving V a) :
    Fin a ≃ {v : V // f.val v ≠ v} :=
  (Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_eq_nat_card] using f.property)).symm

noncomputable def movedMapCode [Fintype V] {a : ℕ} (f : MapsMoving V a) :
    (Fin a → V) × (Fin a → V) :=
  (fun i => (movedEnumeration f i).val, fun i => f.val (movedEnumeration f i).val)

theorem movedMapCode_injective [Fintype V] (a : ℕ) :
    Function.Injective (movedMapCode (V := V) (a := a)) := by
  intro f g h
  have hpos (i : Fin a) : (movedEnumeration f i).val = (movedEnumeration g i).val :=
    congrFun (congrArg Prod.fst h) i
  have hval (i : Fin a) :
      f.val (movedEnumeration f i).val = g.val (movedEnumeration g i).val :=
    congrFun (congrArg Prod.snd h) i
  apply Subtype.ext
  funext x
  by_cases hf : f.val x = x
  · have hg : g.val x = x := by
      by_contra hg
      let i := (movedEnumeration g).symm ⟨x, hg⟩
      have hi : (movedEnumeration g i).val = x :=
        congrArg Subtype.val ((movedEnumeration g).apply_symm_apply ⟨x, hg⟩)
      have hfi : (movedEnumeration f i).val = x := (hpos i).trans hi
      exact (movedEnumeration f i).property (hfi ▸ hf)
    exact hf.trans hg.symm
  · let i := (movedEnumeration f).symm ⟨x, hf⟩
    have hi : (movedEnumeration f i).val = x :=
      congrArg Subtype.val ((movedEnumeration f).apply_symm_apply ⟨x, hf⟩)
    have hgi : (movedEnumeration g i).val = x := (hpos i).symm.trans hi
    simpa only [hi, hgi] using hval i

theorem card_mapsMoving_le [Fintype V] (a : ℕ) :
    Nat.card (MapsMoving V a) ≤ Nat.card V ^ (2 * a) := by
  have h := Nat.card_le_card_of_injective
    (movedMapCode (V := V) (a := a)) (movedMapCode_injective (V := V) a)
  calc
    _ ≤ Nat.card ((Fin a → V) × (Fin a → V)) := h
    _ = Nat.card V ^ (2 * a) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add]
      congr 1
      omega

theorem movedCount_le_card [Finite V] (f : V → V) : movedCount f ≤ Nat.card V :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem movedCount_eq_zero_iff [Finite V] (f : V → V) : movedCount f = 0 ↔ f = id := by
  constructor
  · intro h
    funext x
    by_contra hx
    haveI : Nonempty {v : V // f v ≠ v} := ⟨⟨x, hx⟩⟩
    exact (Nat.card_pos (α := {v : V // f v ≠ v})).ne' h
  · rintro rfl
    simp [movedCount]

end EntropyConesInGraphHomomorphismProfiles

