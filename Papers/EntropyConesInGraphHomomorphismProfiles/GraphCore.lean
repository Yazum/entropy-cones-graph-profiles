import Papers.EntropyConesInGraphHomomorphismProfiles.AnchoredTemplateGluing

/-!
# Rigid templates and their common core

Rigidity is the literal assertion that every graph endomorphism is the identity.
A core has only automorphisms as endomorphisms. A core-retraction certificate
contains actual graph maps and their verified left-inverse identity.
-/

namespace EntropyConesInGraphHomomorphismProfiles

variable {V W : Type*}

/-- Endomorphism rigidity, including both injective and noninjective maps. -/
def EndomorphismRigid (H : SimpleGraph V) : Prop :=
  ∀ f : H →g H, f = SimpleGraph.Hom.id

/-- Every endomorphism is a graph automorphism. For finite graphs this is the
usual core property. -/
def IsCore (H : SimpleGraph V) : Prop :=
  ∀ f : H →g H, ∃ e : H ≃g H, e.toHom = f

theorem EndomorphismRigid.isCore {H : SimpleGraph V}
    (hH : EndomorphismRigid H) : IsCore H := by
  intro f
  exact ⟨(SimpleGraph.Iso.refl : H ≃g H), (hH f).symm⟩

theorem IsCore.endomorphism_injective {H : SimpleGraph V}
    (hH : IsCore H) (f : H →g H) : Function.Injective f := by
  obtain ⟨e, he⟩ := hH f
  rw [← he]
  exact e.injective

/-- A designated induced copy of a core together with a genuine graph retraction. -/
structure CoreRetract (H : SimpleGraph V) (G : SimpleGraph W) where
  inclusion : H ↪g G
  retraction : G →g H
  retraction_inclusion : retraction.comp inclusion.toHom = SimpleGraph.Hom.id
  core : IsCore H

namespace TemplateGluing

variable {I : Type*}

/-- Every template gluing has the same rigid template as its core. -/
noncomputable def coreRetract (H : SimpleGraph V) (S : I → Set V)
    (hH : EndomorphismRigid H) : CoreRetract H (graph H S) where
  inclusion := copy H S none
  retraction := projection H S
  retraction_inclusion := projection_copy H S none
  core := hH.isCore

end TemplateGluing

namespace AnchoredTemplateGluing

variable {B : Type*} {J : B → Type*}

/-- The common-core certificate for any chosen block of the transfer graph. -/
noncomputable def coreRetract (H : SimpleGraph V) (A : Set V)
    (S : ∀ b, J b → Set V) (hH : EndomorphismRigid H) (b : B) :
    CoreRetract H (graph H A S) where
  inclusion := copy H A S b none
  retraction := projection H A S
  retraction_inclusion := projection_copy H A S b none
  core := hH.isCore

end AnchoredTemplateGluing

end EntropyConesInGraphHomomorphismProfiles

