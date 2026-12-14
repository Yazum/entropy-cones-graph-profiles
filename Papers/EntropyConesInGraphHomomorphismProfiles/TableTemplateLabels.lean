import Papers.EntropyConesInGraphHomomorphismProfiles.TableHostSizes

/-! # Canonical table labels for an arbitrary fixed rigid template -/

open scoped BigOperators Classical

namespace EntropyConesInGraphHomomorphismProfiles
namespace TableHost

noncomputable section

variable {I V : Type}

/-- The row vertex and the distinct active roots form one embedded Option. -/
def distinguishedEmbedding (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) : Option I ↪ V where
  toFun
    | none => z
    | some i => a i
  inj' := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact (hz ⟨j, h.symm⟩).elim
    | some i =>
      cases y with
      | none => exact (hz ⟨i, h⟩).elim
      | some j => exact congrArg some (a.injective h)

abbrev OtherVertex (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :=
  {v : V // v ∉ Set.range (distinguishedEmbedding a z hz)}

/-- This is only a relabeling of the same template, with all other vertices retained. -/
def templateLabels (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :
    Label I (OtherVertex a z hz) ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective (distinguishedEmbedding a z hz)
    (distinguishedEmbedding a z hz).injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun v => v ∈ Set.range (distinguishedEmbedding a z hz)))

@[simp] theorem templateLabels_row (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :
    templateLabels a z hz (Sum.inl none) = z := rfl

@[simp] theorem templateLabels_active (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) (i : I) :
    templateLabels a z hz (Sum.inl (some i)) = a i := rfl

@[simp] theorem templateLabels_other (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (j : OtherVertex a z hz) : templateLabels a z hz (Sum.inr j) = j.1 := rfl

def relabeledTemplate (H : SimpleGraph V) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :
    SimpleGraph (Label I (OtherVertex a z hz)) :=
  H.comap (templateLabels a z hz).toEmbedding

def templateIso (H : SimpleGraph V) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :
    relabeledTemplate H a z hz ≃g H := SimpleGraph.Iso.comap (templateLabels a z hz) H

theorem rigid_of_iso {W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (e : H ≃g G) (hG : EndomorphismRigid G) : EndomorphismRigid H := by
  intro f
  have hh := hG (e.toHom.comp (f.comp e.symm.toHom))
  ext v
  apply e.injective
  have hv := congrArg (fun q : G →g G => q (e v)) hh
  simpa using hv

theorem relabeledTemplate_rigid (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :
    EndomorphismRigid (relabeledTemplate H a z hz) :=
  rigid_of_iso (templateIso H a z hz) hH

theorem relabeledTemplate_star (H : SimpleGraph V) (a : I ↪ V) (z : V)
    (hz : z ∉ Set.range a) (hstar : ∀ i, H.Adj z (a i)) :
    ∀ i, (relabeledTemplate H a z hz).Adj (Sum.inl none) (Sum.inl (some i)) :=
  hstar

variable [Fintype I] [Fintype V]

/-- The actual count host for the original, unchanged graph H. -/
abbrev originalCountHost (T : QuasiUniformTable I) (H : SimpleGraph V)
    (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :=
  countGraph T (relabeledTemplate H a z hz)

theorem homCount_originalCountHost (T : QuasiUniformTable I) (H : SimpleGraph V)
    (hH : EndomorphismRigid H) (a : I ↪ V) (z : V) (hz : z ∉ Set.range a)
    (hstar : ∀ i, H.Adj z (a i)) :
    homCount H (originalCountHost T H a z hz) = T.rows.card := by
  rw [← homCount_source_iso _ H _ (templateIso H a z hz)]
  exact homCount_countGraph T _ (relabeledTemplate_rigid H hH a z hz)
    (relabeledTemplate_star H a z hz hstar)

/-- The actual equal-size type host for the original, unchanged graph H. -/
abbrev originalDensityHost (T : QuasiUniformTable I) (R : ℕ) (H : SimpleGraph V)
    (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) :=
  densityGraph T R (relabeledTemplate H a z hz)

theorem homDensity_originalDensityHost (T : QuasiUniformTable I) (R : ℕ)
    (hR : 0 < R) (hrow : T.rows.card ∣ R)
    (halpha : ∀ i, Fintype.card (T.alphabet i) ∣ R)
    (H : SimpleGraph V) (hH : EndomorphismRigid H)
    (a : I ↪ V) (z : V) (hz : z ∉ Set.range a) (hstar : ∀ i, H.Adj z (a i)) :
    homDensity H (originalDensityHost T R H a z hz) =
      1 / ((Fintype.card V : ℝ) ^ Fintype.card V *
        ∏ i, (Fintype.card (T.alphabet i) : ℝ)) := by
  rw [← homDensity_source_iso _ H _ (templateIso H a z hz)]
  have hh := homDensity_densityGraph T R hR hrow halpha _
    (relabeledTemplate_rigid H hH a z hz) (relabeledTemplate_star H a z hz hstar)
  rw [Fintype.card_congr (templateLabels a z hz)] at hh
  exact hh

#print axioms homDensity_originalDensityHost
#print axioms homCount_originalCountHost

end
end TableHost
end EntropyConesInGraphHomomorphismProfiles
