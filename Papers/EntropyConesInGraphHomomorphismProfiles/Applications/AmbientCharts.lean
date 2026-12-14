import Papers.EntropyConesInGraphHomomorphismProfiles.VerifiedMain

/-! # Ambient rational matrices for the two charts -/

open scoped Classical
namespace EntropyConesInGraphHomomorphismProfiles.Applications
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J]

def readQ (M : J → I → ℚ) (x : I → ℝ) (j : J) : ℝ :=
  ∑ i, (M j i : ℝ) * x i

def readZ (M : J → I → ℤ) (x : I → ℝ) (j : J) : ℝ :=
  ∑ i, (M j i : ℝ) * x i

def pullRows (L : K → J → ℤ) (P : J → I → ℚ) (r : K) (i : I) : ℚ :=
  ∑ j, (L r j : ℚ) * P j i

theorem read_pullRows (L : K → J → ℤ) (P : J → I → ℚ) (x : I → ℝ) :
    readQ (pullRows L P) x = readZ L (readQ P x) := by
  funext r
  simp only [readZ,readQ,pullRows,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype J] in
theorem read_rational_map (f : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (g : (I → ℚ) → (J → ℚ))
    (h : ∀ y : I → ℚ, f (fun i => (y i : ℝ)) = fun j => (g y j : ℝ)) :
    ∃ P : J → I → ℚ, readQ P = f := by
  let e (i : I) (k : I) : ℚ := if k = i then 1 else 0
  refine ⟨fun j i => g (e i) j,?_⟩
  funext x j
  have hx : (∑ i, x i • (fun k => (e i k : ℝ))) = x := by
    funext k
    simp [Finset.sum_apply, e, apply_ite Rat.cast, mul_ite]
  calc
    _ = (∑ i, x i • f (fun k => (e i k : ℝ))) j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, readQ]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = f x j := by
      have he := congrArg f hx
      simp only [map_sum,map_smul] at he
      exact congrFun he j

structure Chart (C : Set (I → ℝ)) (F : Set (J → ℝ)) where
  project : I → J → ℚ
  includeRows : J → I → ℚ
  image : readQ includeRows '' C = F
  left : Function.LeftInverse (readQ project) (readQ includeRows)

theorem Chart.project_image {C : Set (I → ℝ)} {F : Set (J → ℝ)} (e : Chart C F) :
    readQ e.project '' F = C := by
  refine (congrArg (Set.image (readQ e.project)) e.image.symm).trans ?_
  rw [Set.image_image]
  have h : ∀ x, readQ e.project (readQ e.includeRows x) = x := e.left
  simp only [h, Set.image_id']

theorem Chart.exact {C : Set (I → ℝ)} {F : Set (J → ℝ)} (e : Chart C F) (L : K → I → ℤ) :
    readQ (pullRows L e.project) '' F = readZ L '' C := by
  refine Eq.trans ?_ (congrArg (Set.image (readZ L)) e.project_image)
  rw [Set.image_image]
  exact congrArg (fun f => f '' F) (funext (read_pullRows L e.project))


end
end EntropyConesInGraphHomomorphismProfiles.Applications
