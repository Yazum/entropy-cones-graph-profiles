import Papers.EntropyConesInGraphHomomorphismProfiles.GraphCore
import Papers.EntropyConesInGraphHomomorphismProfiles.FiniteUniformTables
import Papers.EntropyConesInGraphHomomorphismProfiles.UniformFiniteLaws

/-!
# Ordinary simple hosts encoding actual finite tables

The auxiliary labels index vertex types in a construction of an ordinary
SimpleGraph. They are not colors in its homomorphism language. Rigidity proves
that every graph homomorphism has the prescribed types.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I J : Type}

/-- Template types: the row type, the active letter types, and all other types. -/
abbrev Label (I J : Type) := Option I ⊕ J

def Vertex (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ) :=
  (T.rows × Fin c₀) ⊕ ((Σ i, T.alphabet i × Fin (c i)) ⊕ (Σ j, Fin (d j)))

instance vertexFintype [Fintype I] [Fintype J] (T : QuasiUniformTable I)
    (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ) : Fintype (Vertex T c₀ c d) :=
  inferInstanceAs (Fintype (_ ⊕ (_ ⊕ _)))

variable (T : QuasiUniformTable I) (c₀ : ℕ) (c : I → ℕ) (d : J → ℕ)

def label : Vertex T c₀ c d → Label I J
  | Sum.inl _ => Sum.inl none
  | Sum.inr (Sum.inl q) => Sum.inl (some q.1)
  | Sum.inr (Sum.inr q) => Sum.inr q.1

/-- Only row--letter pairs acquire extra matching constraints. -/
def Matches : Vertex T c₀ c d → Vertex T c₀ c d → Prop
  | Sum.inl r, Sum.inr (Sum.inl q) => r.1.1 q.1 = q.2.1
  | Sum.inr (Sum.inl q), Sum.inl r => r.1.1 q.1 = q.2.1
  | _, _ => True

theorem matches_symm (x y : Vertex T c₀ c d) : Matches T c₀ c d x y → Matches T c₀ c d y x := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> exact id

/-- The actual uncolored finite simple host. -/
def graph (H : SimpleGraph (Label I J)) : SimpleGraph (Vertex T c₀ c d) where
  Adj x y := H.Adj (label T c₀ c d x) (label T c₀ c d y) ∧ Matches T c₀ c d x y
  symm := by
    intro x y h
    exact ⟨h.1.symm, matches_symm T c₀ c d x y h.2⟩
  loopless := ⟨fun x h => H.ne_of_adj h.1 rfl⟩

def projection (H : SimpleGraph (Label I J)) : graph T c₀ c d H →g H where
  toFun := label T c₀ c d
  map_rel' h := h.1

theorem hom_label (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (f : H →g graph T c₀ c d H) (v : Label I J) : label T c₀ c d (f v) = v :=
  congrArg (fun g : H →g H => g v) (hH ((projection T c₀ c d H).comp f))

theorem hom_row_image (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (f : H →g graph T c₀ c d H) :
    ∃ (r : T.rows) (a : Fin c₀), f (Sum.inl none) = Sum.inl (r, a) := by
  have ht := hom_label T c₀ c d H hH f (Sum.inl none)
  cases hx : f (Sum.inl none) with
  | inl r => exact ⟨r.1, r.2, rfl⟩
  | inr x => rcases x with x | x <;> simp [hx, label] at ht

theorem hom_active_image (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (f : H →g graph T c₀ c d H) (i : I) :
    ∃ (a : T.alphabet i) (q : Fin (c i)),
      f (Sum.inl (some i)) = Sum.inr (Sum.inl ⟨i, (a, q)⟩) := by
  have ht := hom_label T c₀ c d H hH f (Sum.inl (some i))
  cases hx : f (Sum.inl (some i)) with
  | inl r => simp [hx, label] at ht
  | inr x =>
    rcases x with ⟨j, a, q⟩ | ⟨j, q⟩
    · have hj : j = i := by simpa [hx, label] using ht
      subst j
      exact ⟨a, q, rfl⟩
    · simp [hx, label] at ht

theorem hom_other_image (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (f : H →g graph T c₀ c d H) (j : J) :
    ∃ q : Fin (d j), f (Sum.inr j) = Sum.inr (Sum.inr ⟨j, q⟩) := by
  have ht := hom_label T c₀ c d H hH f (Sum.inr j)
  cases hx : f (Sum.inr j) with
  | inl r => simp [hx, label] at ht
  | inr x =>
    rcases x with ⟨i, a, q⟩ | ⟨k, q⟩
    · simp [hx, label] at ht
    · have hk : k = j := by simpa [hx, label] using ht
      subst k
      exact ⟨q, rfl⟩

/-- A row and all independent duplicate choices. -/
abbrev Choices := T.rows × Fin c₀ × (∀ i, Fin (c i)) × (∀ j, Fin (d j))

def choiceVertex (q : Choices T c₀ c d) : Label I J → Vertex T c₀ c d
  | Sum.inl none => Sum.inl (q.1, q.2.1)
  | Sum.inl (some i) => Sum.inr (Sum.inl ⟨i, (q.1.1 i, q.2.2.1 i)⟩)
  | Sum.inr j => Sum.inr (Sum.inr ⟨j, q.2.2.2 j⟩)

@[simp] theorem label_choiceVertex (q : Choices T c₀ c d) (v : Label I J) :
    label T c₀ c d (choiceVertex T c₀ c d q v) = v := by
  rcases v with (_ | i) | j <;> rfl

def homOfChoices (H : SimpleGraph (Label I J)) (q : Choices T c₀ c d) :
    H →g graph T c₀ c d H where
  toFun := choiceVertex T c₀ c d q
  map_rel' := by
    intro x y h
    refine ⟨by simpa only [label_choiceVertex] using h, ?_⟩
    rcases x with (_ | i) | j <;> rcases y with (_ | k) | l <;> trivial

theorem homOfChoices_injective (H : SimpleGraph (Label I J)) :
    Function.Injective (homOfChoices T c₀ c d H) := by
  intro q r h
  have h₀ := congrArg (fun f : H →g graph T c₀ c d H => f (Sum.inl none)) h
  change Sum.inl (q.1, q.2.1) = Sum.inl (r.1, r.2.1) at h₀
  have hp : (q.1, q.2.1) = (r.1, r.2.1) := Sum.inl.inj h₀
  have hrow : q.1 = r.1 := congrArg (fun z : T.rows × Fin c₀ => z.1) hp
  have hcopy : q.2.1 = r.2.1 := congrArg (fun z : T.rows × Fin c₀ => z.2) hp
  have hi : q.2.2.1 = r.2.2.1 := by
    funext i
    have hh := congrArg (fun f : H →g graph T c₀ c d H => f (Sum.inl (some i))) h
    change (Sum.inr (Sum.inl ⟨i, (q.1.1 i, q.2.2.1 i)⟩) : Vertex T c₀ c d) =
      Sum.inr (Sum.inl ⟨i, (r.1.1 i, r.2.2.1 i)⟩) at hh
    exact congrArg (fun z : T.alphabet i × Fin (c i) => z.2)
      (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hh))).2)
  have hj : q.2.2.2 = r.2.2.2 := by
    funext j
    have hh := congrArg (fun f : H →g graph T c₀ c d H => f (Sum.inr j)) h
    change (Sum.inr (Sum.inr ⟨j, q.2.2.2 j⟩) : Vertex T c₀ c d) = Sum.inr (Sum.inr ⟨j, r.2.2.2 j⟩) at hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hh))).2
  exact Prod.ext hrow (Prod.ext hcopy (Prod.ext hi hj))

theorem homOfChoices_surjective (H : SimpleGraph (Label I J))
    (hH : EndomorphismRigid H) (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    Function.Surjective (homOfChoices T c₀ c d H) := by
  intro f
  obtain ⟨r, q₀, h₀⟩ := hom_row_image T c₀ c d H hH f
  choose a q hq using hom_active_image T c₀ c d H hH f
  choose s hs using hom_other_image T c₀ c d H hH f
  have ha (i : I) : r.1 i = a i := by
    have hh := (f.map_adj (hstar i)).2
    rw [h₀, hq i] at hh
    exact hh
  refine ⟨(r, q₀, q, s), ?_⟩
  ext v
  rcases v with (_ | i) | j
  · exact h₀.symm
  · change Sum.inr (Sum.inl ⟨i, (r.1 i, q i)⟩) = f (Sum.inl (some i))
    rw [ha]
    exact (hq i).symm
  · exact (hs j).symm

/-- A literal equivalence with the actual homomorphism type. -/
def homEquiv (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    Choices T c₀ c d ≃ (H →g graph T c₀ c d H) :=
  Equiv.ofBijective (homOfChoices T c₀ c d H)
    ⟨homOfChoices_injective T c₀ c d H, homOfChoices_surjective T c₀ c d H hH hstar⟩

theorem homCount_eq [Fintype I] [Fintype J]
    (H : SimpleGraph (Label I J)) (hH : EndomorphismRigid H)
    (hstar : ∀ i, H.Adj (Sum.inl none) (Sum.inl (some i))) :
    homCount H (graph T c₀ c d H) = T.rows.card * c₀ * (∏ i, c i) * ∏ j, d j := by
  change Nat.card (H →g graph T c₀ c d H) = _
  rw [← Nat.card_congr (homEquiv T c₀ c d H hH hstar), Nat.card_eq_fintype_card]
  simp only [Choices, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_pi, mul_assoc]

#print axioms homEquiv
#print axioms homCount_eq

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles




