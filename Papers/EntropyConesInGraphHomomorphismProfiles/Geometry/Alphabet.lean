import Papers.EntropyConesInGraphHomomorphismProfiles.Applications.BitCoordinates
import Papers.EntropyConesInGraphHomomorphismProfiles.EntropyClosure

/-! # Entropy vectors on one finite alphabet

A joint law may be supported on only part of a common alphabet power.
Padding with zero mass does not change any observed entropy. We keep the
nonempty subset coordinates, in bits, and take ordinary topological closure.
-/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Geometry
noncomputable section
open Applications

/-- Joint laws on an unrestricted common finite alphabet, in bits. -/
def CommonLaws (p : ℕ) : Set (Subsets p → ℝ) :=
  {h | ∃ (k : ℕ) (w : (Fin p → Fin k) → ℝ),
    (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
    ∀ S : Subsets p, h S =
      (∑ y : S.val → Fin k, Real.negMulLog
        (∑ x : Fin p → Fin k, if (fun i : S.val => x i.1) = y then w x else 0)) / Real.log 2}

private theorem sum_eq {T : Type} {a b : Fintype T} {f g : T → ℝ}
    (h : ∀ x, f x = g x) : (@Finset.univ T a).sum f = (@Finset.univ T b).sum g :=
  Finset.sum_congr (congrArg (@Finset.univ T) (Subsingleton.elim a b)) fun x _ => h x

private theorem joint_entropy {p k : ℕ} (w : (Fin p → Fin k) → ℝ) (A : Finset (Fin p)) :
    entropyVector (α := fun _ : Fin p => Fin k) w id A =
      ∑ y : A → Fin k, Real.negMulLog
        (∑ x : Fin p → Fin k, if (fun i : A => x i.1) = y then w x else 0) := by
  unfold entropyVector finiteEntropy marginalWeight finitePushforward restrictObservation
  refine sum_eq fun y => congrArg Real.negMulLog (sum_eq fun x => ?_)
  by_cases h : (fun i : A => x i.1) = y <;> simp only [id_eq, h, ↓reduceIte]

/-- The common alphabet can be the disjoint union of all the old alphabets.
The joint law is pushed forward only once, simultaneously for all subsets. -/
theorem padding_entropy {p k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {α : Fin p → Type} [∀ i, Fintype (α i)]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i)
    (e : ∀ i, α i ↪ Fin k) (A : Finset (Fin p)) :
    entropyVector (α := fun _ : Fin p => Fin k)
      (finitePushforward w (fun x i => e i (X x i))) id A = entropyVector w X A := by
  let emb : (∀ i : A, α i.1) → (A → Fin k) := fun y i => e i.1 (y i)
  have hi : Function.Injective emb := by
    intro y z hyz
    funext i
    exact (e i.1).injective (congrFun hyz i)
  haveI : Nonempty (∀ i : A, α i.1) := ⟨restrictObservation X A (Classical.arbitrary Ω)⟩
  have he := finiteEntropy_pushforward_injective (marginalWeight_nonneg hw X A) hi
  unfold entropyVector marginalWeight
  unfold marginalWeight at he
  rw [finitePushforward_comp] at he ⊢
  -- The two expressions use propositionally equal finite enumerations.
  refine Eq.trans ?_ (Eq.trans he ?_) <;> unfold finiteEntropy <;> exact sum_eq fun _ => rfl

theorem common_eq_bitVectors (p : ℕ) : CommonLaws p = bitVectors p := by
  apply Set.Subset.antisymm
  · rintro h ⟨k, w, hw, hs, hS⟩
    refine ⟨entropyVector (α := fun _ : Fin p => Fin k) w id,
      ⟨Fin p → Fin k, inferInstance, fun _ => Fin k, fun _ => inferInstance,
        w, id, hw, hs, rfl⟩, ?_⟩
    funext S
    rw [hS S, div_eq_inv_mul]
    change (Real.log 2)⁻¹ * entropyVector (α := fun _ : Fin p => Fin k) w id S.1 = _
    rw [joint_entropy]
  · rintro _ ⟨_, ⟨Ω, hΩ, α, hα, w, X, hw, hs, rfl⟩, rfl⟩
    haveI : Nonempty Ω := by
      by_contra! h
      simp at hs
    let k := Fintype.card (Σ i, α i)
    let e : ∀ i, α i ↪ Fin k := fun i =>
      ⟨fun a => Fintype.equivFin (Σ j, α j) ⟨i, a⟩, by
        intro a b h
        exact sigma_mk_injective (Fintype.equivFin _ |>.injective h)⟩
    let Y : Ω → Fin p → Fin k := fun x i => e i (X x i)
    refine ⟨k, finitePushforward w Y, finitePushforward_nonneg hw Y,
      (sum_finitePushforward w Y).trans hs, ?_⟩
    intro S
    rw [div_eq_inv_mul, ← joint_entropy (finitePushforward w Y) S.1]
    exact congrArg ((Real.log 2)⁻¹ * ·) (padding_entropy hw X e S.1).symm

/-- Ordinary closure of the common-alphabet laws is already the entire
closed entropy cone used in the rational readout statements. -/
theorem common_closure (p : ℕ) :
    closure (CommonLaws p) = (entropyCone p : Set (Subsets p → ℝ)) := by
  rw [common_eq_bitVectors]
  apply Set.Subset.antisymm
  · exact closure_minimal (subset_closedConicHull (bitVectors p)) (entropyCone p).isClosed
  intro h hh
  change h ∈ (entropyCone p : Set (Subsets p → ℝ)) at hh
  rw [entropyCone_eq] at hh
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : Real.log 2 • extendNonemptyContinuous h ∈ closure (EntropicVectors (Fin p)) := by
    rw [← almostEntropicCone_eq_closure]
    exact (almostEntropicCone (Fin p)).smul_mem hh hl.le
  have hm := map_mem_closure
    (continuous_const_smul (Real.log 2)⁻¹ |>.comp restrictNonemptyContinuous.continuous)
    he (t := bitVectors p) (fun x hx => ⟨x, hx, rfl⟩)
  simp only [Function.comp_apply, map_smul, inv_smul_smul₀ hl.ne'] at hm
  change restrictNonemptyLinear (extendNonemptyLinear h) ∈ closure (bitVectors p) at hm
  rwa [restrict_extendNonempty] at hm

end
end EntropyConesInGraphHomomorphismProfiles.Geometry
