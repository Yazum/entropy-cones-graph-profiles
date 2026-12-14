import Papers.EntropyConesInGraphHomomorphismProfiles.TypeClassTables

/-!
# Actual finite quasi-uniform tables

Rows are a finite set of tuples, rather than a probability law with repeated
latent rows. All projections have equal fibers. The type-class constructor
uses only the letters that occur in each singleton projection.
-/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles

noncomputable section

local instance (priority := 100000) tableDecidableEq (β : Type*) : DecidableEq β := Classical.decEq β

/-- Restriction of a tuple to a finite coordinate set. -/
def projectTuple {I : Type*} {α : I → Type*} (A : Finset I) (x : ∀ i, α i) :
    ∀ i : A, α i.1 := fun i => x i.1

/-- A nonempty actual finite table with uniform marginal fibers. -/
structure QuasiUniformTable (I : Type) where
  alphabet : I → Type
  alphabetFintype : ∀ i, Fintype (alphabet i)
  rows : Finset (∀ i, alphabet i)
  rows_nonempty : rows.Nonempty
  uniform_fibers : ∀ (A : Finset I)
    (x : ∀ i : A, alphabet i.1), x ∈ rows.image (projectTuple A) →
    ∀ (y : ∀ i : A, alphabet i.1), y ∈ rows.image (projectTuple A) →
      (rows.filter fun r => projectTuple A r = x).card =
        (rows.filter fun r => projectTuple A r = y).card

attribute [instance] QuasiUniformTable.alphabetFintype

namespace QuasiUniformTable

variable {I : Type}

def projectionSupport (T : QuasiUniformTable I) (A : Finset I) :
    Finset (∀ i : A, T.alphabet i.1) := T.rows.image (projectTuple A)

theorem projectionSupport_nonempty (T : QuasiUniformTable I) (A : Finset I) :
    (T.projectionSupport A).Nonempty := T.rows_nonempty.image _

theorem projectionSupport_card_pos (T : QuasiUniformTable I) (A : Finset I) :
    0 < (T.projectionSupport A).card := Finset.card_pos.mpr (T.projectionSupport_nonempty A)

theorem projectionSupport_card_le_rows (T : QuasiUniformTable I) (A : Finset I) :
    (T.projectionSupport A).card ≤ T.rows.card := Finset.card_image_le

end QuasiUniformTable

variable {J I : Type} [Fintype J] {α : I → Type}

/-- Every column is stored in its actual singleton type class. -/
def typeClassColumns (w : J → ∀ i, α i) (x : WordTypeClass w) :
    ∀ i, WordTypeClass (fun j => w j i) :=
  fun i => typeClassMap w (fun y => y i) x

omit [Fintype J] in
theorem typeClassColumns_injective (w : J → ∀ i, α i) :
    Function.Injective (typeClassColumns w) := by
  intro x y h
  apply Subtype.ext
  funext j i
  exact congrFun (congrArg Subtype.val (congrFun h i)) j

/-- A marginal word is equivalently its collection of column words. -/
def typeClassSubsetColumns (w : J → ∀ i, α i) (A : Finset I)
    (x : WordTypeClass (projectTuple A ∘ w)) :
    ∀ i : A, WordTypeClass (fun j => w j i.1) :=
  fun i => typeClassMap (projectTuple A ∘ w) (fun y => y i) x

omit [Fintype J] in
theorem typeClassSubsetColumns_injective (w : J → ∀ i, α i) (A : Finset I) :
    Function.Injective (typeClassSubsetColumns w A) := by
  intro x y h
  apply Subtype.ext
  funext j i
  exact congrFun (congrArg Subtype.val (congrFun h i)) j

omit [Fintype J] in
theorem projectTuple_typeClassColumns (w : J → ∀ i, α i) (A : Finset I)
    (x : WordTypeClass w) :
    projectTuple A (typeClassColumns w x) =
      typeClassSubsetColumns w A (typeClassMap w (projectTuple A) x) := rfl

/-- The row projection fiber is the same fiber as the marginal type-class map. -/
def typeClassColumnsFiberEquiv (w : J → ∀ i, α i) (A : Finset I)
    (x : WordTypeClass w) :
    {u : WordTypeClass w //
      projectTuple A (typeClassColumns w u) = projectTuple A (typeClassColumns w x)} ≃
    {u : WordTypeClass w //
      typeClassMap w (projectTuple A) u = typeClassMap w (projectTuple A) x} where
  toFun u := ⟨u.1, typeClassSubsetColumns_injective w A u.2⟩
  invFun u := ⟨u.1, congrArg (typeClassSubsetColumns w A) u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem typeClassColumns_fiber_card_eq (w : J → ∀ i, α i) (A : Finset I)
    (x y : WordTypeClass w) :
    Fintype.card {u : WordTypeClass w //
      projectTuple A (typeClassColumns w u) = projectTuple A (typeClassColumns w x)} =
    Fintype.card {u : WordTypeClass w //
      projectTuple A (typeClassColumns w u) = projectTuple A (typeClassColumns w y)} := by
  have hx := Fintype.card_congr (typeClassColumnsFiberEquiv w A x)
  have hy := Fintype.card_congr (typeClassColumnsFiberEquiv w A y)
  have hm := typeClass_fiber_card_eq w (projectTuple A)
    (typeClassMap w (projectTuple A) x) (typeClassMap w (projectTuple A) y)
  simp only [← Nat.card_eq_fintype_card] at hx hy hm ⊢
  exact hx.trans (hm.trans hy.symm)
/-- The actual table whose rows are the column tuples of one empirical type. -/
def typeClassTable (w : J → ∀ i, α i) : QuasiUniformTable I where
  alphabet i := WordTypeClass (fun j => w j i)
  alphabetFintype _ := inferInstance
  rows := Finset.univ.image (typeClassColumns w)
  rows_nonempty := Finset.univ_nonempty.image _
  uniform_fibers := by
    intro A x hx y hy
    obtain ⟨rx, hrx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hrx
    obtain ⟨ry, hry, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hry
    rw [Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (typeClassColumns_injective w),
      Finset.card_image_of_injective _ (typeClassColumns_injective w),
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact typeClassColumns_fiber_card_eq w A u v

/-- Its projected support is exactly the marginal type class, expressed as
column tuples; no marginal extension hypothesis is assumed. -/
theorem typeClassTable_projectionSupport (w : J → ∀ i, α i) (A : Finset I) :
    (typeClassTable w).projectionSupport A =
      Finset.univ.image (typeClassSubsetColumns w A) := by
  ext z
  constructor
  · intro hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨typeClassMap w (projectTuple A) u,
      Finset.mem_univ _, (projectTuple_typeClassColumns w A u).symm⟩
  · intro hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv⟩ := typeClassMap_surjective w (projectTuple A) u
    apply Finset.mem_image.mpr
    refine ⟨typeClassColumns w v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (projectTuple_typeClassColumns w A v).trans
      (congrArg (typeClassSubsetColumns w A) hv)

theorem typeClassTable_projectionSupport_card (w : J → ∀ i, α i) (A : Finset I) :
    ((typeClassTable w).projectionSupport A).card =
      Fintype.card (WordTypeClass (projectTuple A ∘ w)) := by
  calc
    _ = (Finset.univ.image (typeClassSubsetColumns w A)).card :=
      congrArg Finset.card (typeClassTable_projectionSupport w A)
    _ = (Finset.univ : Finset (WordTypeClass (projectTuple A ∘ w))).card :=
      Finset.card_image_of_injective _ (typeClassSubsetColumns_injective w A)
    _ = _ := Finset.card_univ

@[simp] theorem typeClassTable_alphabet_card (w : J → ∀ i, α i) (i : I) :
    Fintype.card ((typeClassTable w).alphabet i) =
      Fintype.card (WordTypeClass (fun j => w j i)) := rfl

theorem typeClassTable_uses_all_letters (w : J → ∀ i, α i) (i : I)
    (a : (typeClassTable w).alphabet i) :
    ∃ r ∈ (typeClassTable w).rows, r i = a := by
  obtain ⟨u, hu⟩ := typeClassMap_surjective w (fun y => y i) a
  exact ⟨typeClassColumns w u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, hu⟩

#print axioms typeClassTable
#print axioms typeClassTable_projectionSupport_card

end

end EntropyConesInGraphHomomorphismProfiles




