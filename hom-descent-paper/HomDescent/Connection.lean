module

public import HomDescent.Coefficient
public import HomDescent.Matrix
public import HomDescent.ModuleLevels
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Recovering the full Hom differential from generator contributions

The primitive data are the action on generators of each connection term
at a single form degree and its bounded matrix of gain that degree.
We prove the decomposition for homogeneous maps, then use the finite
support to obtain it on every bounded operator.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Blocks.ModuleLevels

variable {B : Blocks} (L : B.ModuleLevels) (G : L.differential.tower.Coordinates)
  (R : G.Regularizer)

/-- The signs in the connection formula are evaluated at the degree of the
Hom input. The two decompositions concern the modules themselves. -/
structure ConnectionTerms where
  out : ∀ n, (G.tensor n).X ≃L[ℂ] L.N n
  gen : ∀ n, G.B →L[ℂ] L.M n
  evaluate : ∀ n d (u : B.grade n d) b,
    out n (G.op n u.val b) = (L.coord n d u).val (gen n b)
  filtration : ∀ n q, G.supported (R.F n q) = B.cutoff n q
  input : Fin (R.N + 1) → ∀ n, G.B →L[ℂ] L.M n
  output : Fin (R.N + 1) → ∀ n, L.N n →L[ℂ] L.N n
  src_split : ∀ n b, (L.src n).d (gen n b) = ∑ k, input k n b
  tgt_split : ∀ n y, (L.tgt n).d (out n y) =
    out n ((G.tensor n).map (G.tensor n) (R.d n) y) + ∑ k, output k n (out n y)
  matrix : ∀ k : Fin (R.N + 1), B.Matrix k.val
  generator : ∀ (k : Fin (R.N + 1)) n d (u : B.grade n d) b,
    out n (G.op n (B.down (Nat.le_add_right n k.val)
      ((matrix k).op n u.val)) b) =
    output k n ((L.coord n d u).val (gen n b)) -
      (-1 : ℂ) ^ d • (L.coord n d u).val (input k n b)

namespace ConnectionTerms

variable {L G}

/-- The coefficient differential in block coordinates. -/
def principal (n : ℕ) : B.X n →L[ℂ] B.X n := G.act (R.d n)

variable {R} (M : L.ConnectionTerms G R)

/-- Sum all connection terms after projection to their original level. -/
def total (n) : B.X n →L[ℂ] B.X n :=
  principal R n + ∑ k : Fin (R.N + 1),
    (B.down (Nat.le_add_right n k.val)).comp ((M.matrix k).op n)

theorem total_apply (n) (x : B.X n) :
    M.total n x = principal R n x + ∑ k : Fin (R.N + 1),
      B.down (Nat.le_add_right n k.val) ((M.matrix k).op n x) := by
  simp only [total, add_apply, sum_apply, ContinuousLinearMap.comp_apply]

/-- Evaluate the signed Hom differential on a generator. -/
theorem on_grade (n d) (u : B.grade n d) : L.d n u.val = M.total n u.val := by
  apply (G.op n).injective
  apply ContinuousLinearMap.ext
  intro b
  apply (M.out n).injective
  rw [L.d_on_grade, M.evaluate, L.coord_component]
  change (L.src n).homD (L.tgt n) d (L.coord n d u).val (M.gen n b) = _
  let value : B.X n →L[ℂ] L.N n := (M.out n).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℂ (G.tensor n).X b).comp (G.op n).toContinuousLinearMap)
  have coeff : value (principal R n u.val) =
      M.out n ((G.tensor n).map (G.tensor n) (R.d n) (G.op n u.val b)) :=
    congrArg (fun f : G.B →L[ℂ] (G.tensor n).X ↦ M.out n (f b))
      (G.op_act (R.d n) u.val)
  have term (k : Fin (R.N + 1)) :
      value (B.down (Nat.le_add_right n k.val) ((M.matrix k).op n u.val)) =
        M.output k n ((L.coord n d u).val (M.gen n b)) -
          (-1 : ℂ) ^ d • (L.coord n d u).val (M.input k n b) :=
    M.generator k n d u b
  change _ = value (M.total n u.val)
  rw [Curved.Connection.homD_apply, M.src_split, map_sum, Finset.smul_sum,
    M.total_apply, map_add, map_sum, coeff]
  simp only [term, Finset.sum_sub_distrib, ← M.evaluate n d u b, M.tgt_split]
  abel

/-- No density of smooth Hom in the Banach Hom spaces is needed. -/
theorem total_eq (n) : L.d n = M.total n := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← B.sum_parts n x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ M.on_grade n k (B.part n k x)

theorem reindex {N : ℕ} (k : Fin N) (n : ℕ) : n + 1 + k.val ≤ n + k.succ.val := by
  rw [Fin.val_succ]
  omega

def formZero (n : ℕ) : B.X n →L[ℂ] B.X n := (M.matrix 0).op n

def positive (k : Fin R.N) (n : ℕ) : B.X n →L[ℂ] B.X (n + 1 + k.val) :=
  (B.down (reindex k n)).comp ((M.matrix k.succ).op n)

theorem positive_compat (k : Fin R.N) (n : ℕ) (x : B.X (n + 1)) :
    B.down (Nat.add_le_add_right (Nat.le_succ (n + 1)) k.val) (M.positive k (n + 1) x) =
      M.positive k n (B.down (Nat.le_succ n) x) := by
  rw [positive, positive, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← (M.matrix k.succ).compat]
  let y := (M.matrix k.succ).op (n + 1) x
  exact (L.differential.tower.down_comp
    (Nat.add_le_add_right (Nat.le_succ (n + 1)) k.val) (reindex k (n + 1)) y).trans
      (L.differential.tower.down_comp (reindex k n)
        (Nat.add_le_add_right (Nat.le_succ n) k.succ.val) y).symm

theorem decomposition (n) (x : B.X n) :
    L.d n x = principal R n x + M.formZero n x +
      ∑ k : Fin R.N, B.down
        ((Nat.le_succ n).trans (Nat.le_add_right (n + 1) k.val)) (M.positive k n x) := by
  rw [M.total_eq, M.total_apply, Fin.sum_univ_succ, ← add_assoc]
  congr 1
  · exact congrArg (principal R n x + ·)
      (L.differential.tower.down_self n ((M.matrix 0).op n x))
  · apply Finset.sum_congr rfl
    intro k _
    rw [positive, ContinuousLinearMap.comp_apply]
    exact (L.differential.tower.down_comp
      ((Nat.le_succ n).trans (Nat.le_add_right (n + 1) k.val)) (reindex k n)
      ((M.matrix k.succ).op n x)).symm

/-- The coefficient action and connection matrices provide every input to
the form-degree argument, including the empty sum for `N = 0`. -/
def insertions : Tower.Coordinates.Insertions R where
  E₀ := M.formZero
  E := M.positive
  E₀_degree := (M.matrix 0).degree
  E_degree k n d x hx :=
    B.post_grade (fun i ↦ B.p i (reindex k n)) ((M.matrix k.succ).degree n d x hx)
  E₀_compat := (M.matrix 0).compat
  E_compat := M.positive_compat
  E₀_preserves n q x hx := by
    rw [M.filtration] at hx ⊢
    exact (M.matrix 0).preserves n q x hx
  decomposition := M.decomposition

end ConnectionTerms
end HomDescent.Blocks.ModuleLevels
