module

public import Submersion.Factorization.Compression.Reduction
public import Submersion.Factorization.GramJets.Operators
public import Submersion.Factorization.Positive.Orientation

/-!
# Euclidean rows and the matrix Gram identity
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets
open scoped InnerProductSpace

variable {p k : ℕ} {I : Set ℝ} {x : ℝ}

def row (i : Fin p) : Mat p k →L[ℝ] Space k :=
  (coord k).symm.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

def matrix (w : ℝ → Space p) (q : ℝ → Space k) (x : ℝ) : Mat p k :=
  fun i j ↦ w x i * q x j

def scalar (w : ℝ → Space p) (i : Fin p) (x : ℝ) := w x i

theorem row_matrix (w : ℝ → Space p) (q : ℝ → Space k) (i : Fin p) :
    row i ∘ matrix w q = scalar w i • q := rfl

theorem matrix_regular {w : ℝ → Space p} {q : ℝ → Space k} {s : WithTop ℕ∞}
    (a : ContDiffOn ℝ s w I) (b : ContDiffOn ℝ s q I) :
    ContDiffOn ℝ s (matrix w q) I :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
    (contDiffOn_euclidean.mp a i).mul (contDiffOn_euclidean.mp b j)

theorem row_inner (M : Mat p k) (i j : Fin p) :
    ⟪row i M, row j M⟫_ℝ = GramJets.gram M i j := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem row_sum (M : Mat p k) :
    frobenius M = √(∑ i, ‖row i M‖^2) := by
  unfold Interval.frobenius
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, row_inner]
  simp only [GramJets.gram, sq]

theorem gram_entries {G : ℝ → Op p} {w : ℝ → Space p} (d : Positive.Root I G w)
    (hx : x ∈ I) (i j : Fin p) : entries (G x) i j = w x i * w x j := by
  unfold entries
  rw [d.eq _ hx, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, mul_comm]

theorem matrix_gram {G : ℝ → Op p} {w : ℝ → Space p} {q : ℝ → Space k}
    (d : Positive.Root I G w) (c : UnitCurve I q) (hx : x ∈ I) :
    GramJets.gram (matrix w q x) = entries (G x) := by
  funext i j
  rw [← row_inner, gram_entries d hx]
  change ⟪w x i • q x, w x j • q x⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    c.unit _ hx, one_pow, mul_one]

theorem row_jet {C : ℝ → Mat p k} (s : ContDiffAt ℝ 2 C x) (i : Fin p) (j : ℕ)
    (hj : j ≤ 2) :
    iteratedDeriv j (row i ∘ C) x = row i (iteratedDeriv j C x) := by
  have le : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  rw [iteratedDeriv_eq_iteratedFDeriv, (row i).iteratedFDeriv_comp_left s le,
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

end Submersion.Factorization.Compression
