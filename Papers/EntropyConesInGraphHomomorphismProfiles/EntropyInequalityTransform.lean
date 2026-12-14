import Papers.EntropyConesInGraphHomomorphismProfiles.RelativeEntropyCone
import Papers.EntropyConesInGraphHomomorphismProfiles.NonpolyhedralInput

/-! # Executable transpose of the rational entropy-coordinate involution -/

open scoped BigOperators

namespace EntropyConesInGraphHomomorphismProfiles

variable {p : ℕ}

/-- The empty coordinate is automatically omitted from the matrix. -/
def entropyCoordinateSelector {K : Type*} [Zero K] [One K]
    (S : Finset (Fin p)) (B : NonemptySubset (Fin p)) : K :=
  if S = B.1 then 1 else 0

/-- The integral matrix of the manuscript's normalized involution. -/
def entropyTransformEntry {K : Type*} [CommRing K]
    (A B : NonemptySubset (Fin p)) : K :=
  (∑ i ∈ A.1, entropyCoordinateSelector {i} B) - entropyCoordinateSelector A.1 B +
    ∑ i ∈ A.1, (entropyCoordinateSelector Finset.univ B -
      entropyCoordinateSelector (Finset.univ.erase i) B)

/-- Applying the transpose to a rational information-inequality vector is an
explicit finite rational computation. -/
def informationToRelativeCoefficients (a : NonemptySubset (Fin p) → ℚ)
    (B : NonemptySubset (Fin p)) : ℚ := ∑ A, a A * entropyTransformEntry A B

section Proofs

open scoped Classical



variable {K : Type*} [CommRing K]

theorem entropyCoordinateSelector_pairing (S : Finset (Fin p))
    (x : NonemptySubset (Fin p) → K) :
    (∑ B, entropyCoordinateSelector S B * x B) = extendNonemptyCoordinates x S := by
  by_cases hS : S.Nonempty
  · have he (B : NonemptySubset (Fin p)) : S = B.1 ↔ (⟨S, hS⟩ : NonemptySubset (Fin p)) = B :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [entropyCoordinateSelector, extendNonemptyCoordinates, hS, he]
  · have he (B : NonemptySubset (Fin p)) : S ≠ B.1 := by
      intro h
      exact hS (h ▸ B.2)
    simp [entropyCoordinateSelector, extendNonemptyCoordinates, hS, he]

private theorem sum_inner_mul (S : Finset (Fin p))
    (f : Fin p → NonemptySubset (Fin p) → K) (x : NonemptySubset (Fin p) → K) :
    (∑ B, (∑ i ∈ S, f i B) * x B) = ∑ i ∈ S, ∑ B, f i B * x B := by
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem entropyTransformEntry_pairing (A : NonemptySubset (Fin p))
    (x : NonemptySubset (Fin p) → K) :
    (∑ B, entropyTransformEntry A B * x B) =
      entropyRelativeMap (extendNonemptyCoordinates x) A.1 := by
  simp only [entropyTransformEntry, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_inner_mul, sum_inner_mul, sum_inner_mul]
  simp only [entropyCoordinateSelector_pairing, entropyRelativeMap_apply,
    Finset.sum_sub_distrib]

theorem entropyTransformEntry_ratCast (A B : NonemptySubset (Fin p)) :
    ((entropyTransformEntry A B : ℚ) : ℝ) = (entropyTransformEntry A B : ℝ) := by
  unfold entropyTransformEntry entropyCoordinateSelector
  push_cast
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero]

/-- The real pairing is exactly the original inequality evaluated on T(x). -/
theorem informationToRelative_pairing (a : NonemptySubset (Fin p) → ℚ)
    (x : NonemptySubset (Fin p) → ℝ) :
    (∑ B, (informationToRelativeCoefficients a B : ℝ) * x B) =
      ∑ A, (a A : ℝ) * entropyRelativeMap (extendNonemptyCoordinates x) A.1 := by
  simp only [informationToRelativeCoefficients, Rat.cast_sum, Rat.cast_mul,
    entropyTransformEntry_ratCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, entropyTransformEntry_pairing]

/-- Coefficient conversion preserves validity, with precisely the approved
external tight-part input and the already proved involution. -/
theorem informationToRelative_valid_iff (hMC : TightPartPreservesAlmostEntropic (Fin p))
    (a : NonemptySubset (Fin p) → ℚ) :
    (∀ h ∈ almostEntropicCone (Fin p), ∑ A, (a A : ℝ) * h A.1 ≤ 0) ↔
      (∀ x ∈ relativeEntropyCone (I := Fin p),
        ∑ B, (informationToRelativeCoefficients a B : ℝ) * x B.1 ≤ 0) := by
  constructor
  · intro hv x hx
    have ht := (mem_relativeEntropyCone_iff hMC x).mp hx
    have he := informationToRelative_pairing a (restrictNonemptyLinear x)
    have hn : extendNonemptyCoordinates (restrictNonemptyLinear x) = x :=
      extend_restrict_normalized x (relativeEntropyCone_normalized hx)
    rw [hn] at he
    apply he.trans_le
    apply hv
    convert ht using 1
    congr 1
    exact congrArg (fun d : DecidableEq (Fin p) =>
      @entropyRelativeMap (Fin p) ℝ inferInstance d inferInstance) (Subsingleton.elim _ _)
  · intro hv h hh
    have hx : entropyRelativeMap h ∈ relativeEntropyCone (I := Fin p) := by
      apply (mem_relativeEntropyCone_iff hMC _).mpr
      convert hh using 1
      trans entropyRelativeMap (entropyRelativeMap h)
      · congr 1
        exact congrArg (fun d : DecidableEq (Fin p) =>
          @entropyRelativeMap (Fin p) ℝ inferInstance d inferInstance) (Subsingleton.elim _ _)
      · exact entropyRelative_involutive h
    have he := informationToRelative_pairing a (restrictNonemptyLinear (entropyRelativeMap h))
    have hn : extendNonemptyCoordinates (restrictNonemptyLinear (entropyRelativeMap h)) =
        entropyRelativeMap h := extend_restrict_normalized _ (relativeEntropyCone_normalized hx)
    rw [hn, entropyRelative_involutive] at he
    exact he ▸ hv _ hx

end Proofs

#print axioms informationToRelative_pairing
#print axioms informationToRelative_valid_iff

#eval informationToRelativeCoefficients (p := 1) (fun _ => 1) ⟨{0}, by decide⟩

end EntropyConesInGraphHomomorphismProfiles




