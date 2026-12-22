module

public import Submersion.Factorization.Compression.Coordinates
public import Submersion.Factorization.Positive.Outer
public import Submersion.Factorization.GramJets.Drop
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive symmetric rank one in the matrix and operator conventions
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets
open scoped InnerProductSpace

variable {p : ℕ} {I : Set ℝ} {G : ℝ → Op p}

structure Data (I : Set ℝ) (G : ℝ → Op p) : Prop where
  interval : I.OrdConnected
  op : IsOpen I
  mem : 0 ∈ I
  smooth : ContDiffOn ℝ ∞ G I
  flat : FlatAt G 0
  positive : ∀ x ∈ I, PSD (entries (G x))
  rank : ∀ x ∈ I \ {0}, (Matrix.of (entries (G x))).rank = 1

theorem entries_matrix (T : Op p) :
    Matrix.of (entries T) = LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis T.toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr]
  rfl

theorem rank_eq (T : Op p) :
    (Matrix.of (entries T)).rank = Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  rw [entries_matrix, Matrix.rank_eq_finrank_range_toLin _ b.toBasis b.toBasis,
    Matrix.toLin_toMatrix]

theorem symmetric_op (T : Op p) (s : PSD (entries T)) (a b : Space p) :
    ⟪T a,b⟫_ℝ = ⟪a,T b⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have eq : LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
    apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
    rw [LinearMap.toMatrix_adjoint, ← entries_matrix]
    exact s.isHermitian
  have h := LinearMap.adjoint_inner_left T.toLinearMap b a
  rw [eq] at h
  exact h

theorem Data.curve (d : Data I G) : PositiveCurve I G := by
  have rapid : Rapid G := by
    simpa using rapid_jet d.op d.mem d.smooth d.flat 0
  refine ⟨d.interval, d.op, d.mem, d.smooth.of_le (by simp),
    d.smooth.mono sdiff_subset, rapid, fun x hx ↦ ?_⟩
  have pos := d.positive x hx.1
  exact Positive.outer _ (symmetric_op _ pos) (positive_form pos)
    ((rank_eq _).symm.trans (d.rank _ hx))

end Submersion.Factorization.Compression
