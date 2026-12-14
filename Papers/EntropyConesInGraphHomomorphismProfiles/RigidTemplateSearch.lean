import Papers.EntropyConesInGraphHomomorphismProfiles.RigidTemplateExistence
import Mathlib.Data.List.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Find

/-!
# A terminating exhaustive search for rigid templates

The computational data are Boolean adjacency matrices. We enumerate them by
a concrete list, test the actual finite graph properties, and use `Nat.find`
to search graph orders. The existence theorem supplies termination only;
no classical choice is used to select the output data.
-/

namespace EntropyConesInGraphHomomorphismProfiles
namespace RigidTemplateSearch

abbrev Matrix (n : ℕ) := (Fin n × Fin n) → Bool

def graph (n : ℕ) (b : Matrix n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ b (u, v) = true ∧ b (v, u) = true
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidableAdj (n : ℕ) (b : Matrix n) : DecidableRel (graph n b).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ = true ∧ _ = true))

theorem rigid_iff_maps {V : Type*} (G : SimpleGraph V) :
    EndomorphismRigid G ↔
      ∀ f : V → V, (∀ u v, G.Adj u v → G.Adj (f u) (f v)) → ∀ v, f v = v := by
  constructor
  · intro h f hf v
    let F : G →g G := ⟨f, fun {u v} huv => hf u v huv⟩
    exact congrArg (fun g : G →g G => g v) (h F)
  · intro h f
    ext v
    exact h f (fun _ _ huv => f.map_adj huv) v

instance decidableRigid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (EndomorphismRigid G) :=
  decidable_of_iff _ (rigid_iff_maps G).symm

instance decidableVertexConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Decidable (VertexConnectedAtLeast G k) :=
  inferInstanceAs (Decidable (∀ D : Finset V, D.card < k →
    (G.induce (D : Set V)ᶜ).Connected))

def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).product (List.finRange n)

theorem mem_indices (n : ℕ) (p : Fin n × Fin n) : p ∈ indices n := by
  rcases p with ⟨i, j⟩
  simp [indices]

def matrices (n : ℕ) : List (Matrix n) :=
  (List.pi (indices n) (fun _ => [false, true])).map
    (fun f p => f p (mem_indices n p))

theorem mem_matrices (n : ℕ) (b : Matrix n) : b ∈ matrices n := by
  apply List.mem_map.mpr
  refine ⟨fun p _ => b p, ?_, rfl⟩
  rw [List.mem_pi]
  intro p _
  cases b p <;> simp

/-- All semantic tests are performed on the finite unweighted graph encoded by `b`. -/
def Check {r : ℕ} (P : SimpleGraph (Fin r)) (k N n : ℕ) (b : Matrix n) : Prop :=
  if h : r ≤ n then
    N ≤ n ∧
      (∀ u v, (graph n b).Adj (Fin.castLE h u) (Fin.castLE h v) ↔ P.Adj u v) ∧
      EndomorphismRigid (graph n b) ∧ VertexConnectedAtLeast (graph n b) k
  else False

instance decidableCheck {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N n : ℕ) (b : Matrix n) : Decidable (Check P k N n b) := by
  unfold Check
  split <;> infer_instance

theorem exists_matrix (n : ℕ) (H : SimpleGraph (Fin n)) :
    ∃ b : Matrix n, graph n b = H := by
  classical
  let b : Matrix n := fun p => decide (H.Adj p.1 p.2)
  refine ⟨b, ?_⟩
  ext u v
  change (u ≠ v ∧ b (u, v) = true ∧ b (v, u) = true) ↔ H.Adj u v
  simp only [b, decide_eq_true_eq]
  constructor
  · exact fun h => h.2.1
  · intro h
    exact ⟨fun he => H.irrefl (he ▸ h), h, H.symm h⟩

theorem exists_check {r : ℕ} (P : SimpleGraph (Fin r)) (k N : ℕ) :
    ∃ n, ∃ b : Matrix n, Check P k N n b := by
  obtain ⟨n, hn, hr, H, hP, hH, hk⟩ :=
    exists_rigid_vertexConnected_initial_extension P k N
  obtain ⟨b, hb⟩ := exists_matrix n H
  refine ⟨n, b, ?_⟩
  simp only [Check, dif_pos hr, hb]
  exact ⟨hn, hP, hH, hk⟩

def HasCandidate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N n : ℕ) : Prop :=
  (matrices n).any (fun b => decide (Check P k N n b)) = true

instance decidableHasCandidate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N n : ℕ) : Decidable (HasCandidate P k N n) :=
  inferInstanceAs (Decidable (_ = true))

theorem exists_hasCandidate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N : ℕ) : ∃ n, HasCandidate P k N n := by
  obtain ⟨n, b, hb⟩ := exists_check P k N
  refine ⟨n, List.any_eq_true.mpr ⟨b, mem_matrices n b, ?_⟩⟩
  exact decide_eq_true hb

/-- The least graph order at which the finite exhaustive search succeeds. -/
def order {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (k N : ℕ) : ℕ :=
  Nat.find (exists_hasCandidate P k N)

theorem order_hasCandidate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N : ℕ) : HasCandidate P k N (order P k N) :=
  Nat.find_spec (exists_hasCandidate P k N)

/-- The first accepted Boolean matrix in the explicit finite enumeration. -/
def matrix {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (k N : ℕ) :
    Matrix (order P k N) :=
  ((matrices (order P k N)).find? (fun b => decide (Check P k N (order P k N) b))).getD
    (fun _ => false)

theorem matrix_check {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N : ℕ) : Check P k N (order P k N) (matrix P k N) := by
  have hh := order_hasCandidate P k N
  have hs : ((matrices (order P k N)).find?
      (fun b => decide (Check P k N (order P k N) b))).isSome := by
    exact List.find?_isSome.mpr (List.any_eq_true.mp hh)
  unfold matrix
  generalize he : (matrices (order P k N)).find?
    (fun b => decide (Check P k N (order P k N) b)) = o at hs ⊢
  cases o with
  | none => simp at hs
  | some b =>
    have hb := List.find?_some he
    exact of_decide_eq_true hb

/-- The computed graph, with all output data obtained by exhaustive finite search. -/
def template {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (k N : ℕ) :
    SimpleGraph (Fin (order P k N)) :=
  graph (order P k N) (matrix P k N)

theorem template_spec {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N : ℕ) :
    ∃ h : r ≤ order P k N,
      N ≤ order P k N ∧
      (∀ u v, (template P k N).Adj (Fin.castLE h u) (Fin.castLE h v) ↔ P.Adj u v) ∧
      EndomorphismRigid (template P k N) ∧ VertexConnectedAtLeast (template P k N) k := by
  have h := matrix_check P k N
  unfold Check at h
  split at h
  · exact ⟨_, h⟩
  · exact h.elim

theorem order_minimal {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (k N n : ℕ) (hn : n < order P k N) :
    ∀ b : Matrix n, ¬Check P k N n b := by
  intro b hb
  apply Nat.find_min (exists_hasCandidate P k N) hn
  exact List.any_eq_true.mpr ⟨b, mem_matrices n b, decide_eq_true hb⟩

end RigidTemplateSearch
end EntropyConesInGraphHomomorphismProfiles

