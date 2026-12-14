import Papers.EntropyConesInGraphHomomorphismProfiles.BinaryCoordinateCounting

/-!
# Restricting fair binary coordinates and excluding pairs

All distributions below are finite counting probabilities.  In particular,
the independent two-edge tests used for common neighbors do not require a
probability-space or independence axiom.
-/

open scoped Classical BigOperators

namespace EntropyConesInGraphHomomorphismProfiles
namespace UniformRandomGraph

variable {E F T : Type*}

def embeddingSubsetsEquiv (e : E ↪ F) :
    Set F ≃ Set E × Set {x : F // x ∉ Set.range e} where
  toFun s := (e ⁻¹' s, Subtype.val ⁻¹' s)
  invFun p := e '' p.1 ∪ Subtype.val '' p.2
  left_inv s := by
    ext x
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ha
      · exact hb
    · intro hx
      by_cases he : x ∈ Set.range e
      · obtain ⟨a, rfl⟩ := he
        exact Or.inl ⟨a, hx, rfl⟩
      · exact Or.inr ⟨⟨x, he⟩, hx, rfl⟩
  right_inv p := by
    apply Prod.ext
    · ext a
      constructor
      · rintro (⟨b, hb, hba⟩ | ⟨b, _, hba⟩)
        · exact e.injective hba ▸ hb
        · exact (b.property ⟨a, hba.symm⟩).elim
      · exact fun ha => Or.inl ⟨a, ha, rfl⟩
    · ext a
      constructor
      · rintro (⟨b, _, hba⟩ | ⟨b, hb, hba⟩)
        · exact (a.property ⟨b, hba⟩).elim
        · exact (Subtype.ext hba : b = a) ▸ hb
      · exact fun ha => Or.inr ⟨a, ha, rfl⟩

def restrictedSubsetsEquiv (e : E ↪ F) (P : Set E → Prop) :
    {s : Set F // P (e ⁻¹' s)} ≃
      {s : Set E // P s} × Set {x : F // x ∉ Set.range e} where
  toFun s := (⟨(embeddingSubsetsEquiv e s.val).1, s.property⟩,
    (embeddingSubsetsEquiv e s.val).2)
  invFun p := ⟨(embeddingSubsetsEquiv e).symm (p.1.val, p.2), by
    change P ((embeddingSubsetsEquiv e ((embeddingSubsetsEquiv e).symm (p.1.val, p.2))).1)
    simpa only [Equiv.apply_symm_apply] using p.1.property⟩
  left_inv s := Subtype.ext ((embeddingSubsetsEquiv e).symm_apply_apply s.val)
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((embeddingSubsetsEquiv e).apply_symm_apply (p.1.val, p.2))
    · change (embeddingSubsetsEquiv e ((embeddingSubsetsEquiv e).symm (p.1.val, p.2))).2 = p.2
      exact congrArg Prod.snd ((embeddingSubsetsEquiv e).apply_symm_apply (p.1.val, p.2))

theorem card_set_eq_two_pow [Finite E] : Nat.card (Set E) = 2 ^ Nat.card E := by
  letI := Fintype.ofFinite E
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

theorem subsetProbability_restrict [Finite E] [Finite F] (e : E ↪ F)
    (P : Set E → Prop) :
    subsetProbability (fun s : Set F => P (e ⁻¹' s)) = subsetProbability P := by
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite F
  have hcard : Nat.card {x : F // x ∉ Set.range e} = Nat.card F - Nat.card E := by
    have hr : Nat.card (Set.range e) = Nat.card E :=
      Nat.card_congr (Equiv.ofInjective e e.injective).symm
    simpa only [← Nat.card_eq_fintype_card, hr] using
      (Fintype.card_subtype_compl (fun x : F => x ∈ Set.range e))
  have he : Nat.card E ≤ Nat.card F := Nat.card_le_card_of_injective e e.injective
  rw [subsetProbability, Nat.card_congr (restrictedSubsetsEquiv e P), Nat.card_prod,
    card_set_eq_two_pow, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, subsetProbability]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]

def binaryPairFiberEquiv (t : T) : {x : T × Bool // x.1 = t} ≃ Bool where
  toFun x := x.val.2
  invFun b := ⟨(t, b), rfl⟩
  left_inv x := by
    obtain ⟨⟨x, b⟩, h⟩ := x
    cases h
    rfl
  right_inv _ := rfl

theorem subsetProbability_ne_univ_of_card_two [Finite E] (hE : Nat.card E = 2) :
    subsetProbability (fun s : Set E => s ≠ Set.univ) = (3 / 4 : ℝ) := by
  letI := Fintype.ofFinite E
  have hc : Nat.card {s : Set E // s ≠ Set.univ} = 2 ^ Nat.card E - 1 := by
    have h := Fintype.card_subtype_compl (fun s : Set E => s = Set.univ)
    simpa only [← Nat.card_eq_fintype_card, card_set_eq_two_pow, Nat.card_unique] using h
  rw [subsetProbability, hc, hE]
  norm_num

/-- In each pair of bits, at least one bit is absent. -/
def NoFullPair (s : Set (T × Bool)) : Prop :=
  ∀ t, ¬((t, false) ∈ s ∧ (t, true) ∈ s)

theorem noFullPair_iff_fibers (s : Set (T × Bool)) :
    NoFullPair s ↔ ∀ t, fiberSubsetsEquiv Prod.fst s t ≠ Set.univ := by
  constructor
  · intro h t he
    apply h t
    constructor
    · have := Set.mem_univ (⟨(t, false), rfl⟩ : {x : T × Bool // x.1 = t})
      rw [← he] at this
      exact this
    · have := Set.mem_univ (⟨(t, true), rfl⟩ : {x : T × Bool // x.1 = t})
      rw [← he] at this
      exact this
  · intro h t ht
    apply h t
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨⟨u, b⟩, hu⟩ := x
    cases hu
    cases b
    · exact ht.1
    · exact ht.2

theorem subsetProbability_noFullPair [Fintype T] :
    subsetProbability (NoFullPair (T := T)) = (3 / 4 : ℝ) ^ Nat.card T := by
  have hevent : NoFullPair (T := T) =
      fun s => ∀ t, fiberSubsetsEquiv Prod.fst s t ≠ Set.univ := by
    funext s
    exact propext (noFullPair_iff_fibers s)
  rw [hevent, subsetProbability_fibers Prod.fst (fun _ s => s ≠ Set.univ)]
  have hlocal (t : T) :
      subsetProbability (fun s : Set {x : T × Bool // x.1 = t} => s ≠ Set.univ) =
        (3 / 4 : ℝ) :=
    subsetProbability_ne_univ_of_card_two
      ((Nat.card_congr (binaryPairFiberEquiv t)).trans (by simp))
  simp only [hlocal, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]

theorem subsetProbability_noFullPair_restrict [Fintype T] [Finite F]
    (e : T × Bool ↪ F) :
    subsetProbability (fun s : Set F => NoFullPair (e ⁻¹' s)) =
      (3 / 4 : ℝ) ^ Nat.card T := by
  rw [subsetProbability_restrict, subsetProbability_noFullPair]

end UniformRandomGraph
end EntropyConesInGraphHomomorphismProfiles

