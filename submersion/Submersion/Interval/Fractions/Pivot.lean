module

public import Submersion.Interval.Fractions.Minor
public import Submersion.Interval.Fractions.Clearing
public import Submersion.Interval.Local.Products

/-!
# Normalized polynomial pivot data

The selected columns are columns of the original matrix. The other two
blocks are polynomials with a uniform degree and value bound, even when
the rational input has arbitrarily small denominators.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a : ℝ} {b q r D s : ℕ} {M : ℝ → Mat b q}

def columns (A : Mat b q) (v : Fin r → Fin q) : Mat b r :=
  fun i l ↦ A i (v l)

theorem columns_image (A : Mat b q) (v : Fin r → Fin q) (w : Fin r → ℝ) :
    ∃ y : Fin q → ℝ, mix A y = mix (columns A v) w := by
  let B := Matrix.of A
  have sub : LinearMap.range (B.submatrix id v).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact Submodule.span_mono fun _ ⟨k, hk⟩ ↦ ⟨v k, hk⟩
  change (B.submatrix id v).mulVec w ∈ LinearMap.range B.mulVecLin
  exact sub ⟨w, rfl⟩

theorem bound_columns {K : ℝ} (h : Bound (window a) s M K) (v : Fin r → Fin q) :
    Bound (window a) s (fun t ↦ columns (M t) v) K :=
  Bound.pi h.jets.1 fun i ↦ Bound.pi h.jets.1 fun l ↦ (h.coord i).coord (v l)

def evaluation (Y : Fin r → Fin q → ℝ[X]) (x : ℝ) : Mat r q :=
  fun i j ↦ (Y i j).eval x

def Small (a : ℝ) (D : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree ≤ D ∧ ∀ t ∈ window a, |P.eval t| ≤ 1

def pivotDegree (b q r D : ℕ) := clearDegree (Index b q r) (minorDegree r D)

/-- Jointly normalized replacement minors provide weights for the columns.
The matrix identity holds even at points of smaller rank. -/
theorem pivot (ha : 0 < a) (h : Entries a D M) (rk : GenericRank a r M) :
    ∃ (v : Fin r → Fin q) (P : ℝ[X]) (Y : Fin r → Fin q → ℝ[X]),
      Small a (pivotDegree b q r D) P ∧ (∃ x ∈ window a, |P.eval x| = 1) ∧
      (∀ i j, Small a (pivotDegree b q r D) (Y i j)) ∧
      ∀ t ∈ window a, P.eval t • M t = mix (columns (M t) v) (evaluation Y t) := by
  obtain ⟨x, hx, rx⟩ := rk.2
  obtain ⟨k, hk⟩ := nonzero_minor rx
  obtain ⟨Q, u, l, y, hy, ey, d, H⟩ := normalize ha
    (f := fun k : Index b q r ↦ fun t ↦ minor (M t) k)
    (regular_minor h) ⟨k, x, hx, hk⟩
  let Y := fun i j ↦ Q (l.1, Function.update l.2 i j)
  have sm (j) : Small a (pivotDegree b q r D) (Q j) :=
    ⟨d j, fun t ht ↦ (H t ht j).1⟩
  refine ⟨l.2, Q l, Y, sm _, ⟨y, hy, ey⟩, fun _ _ ↦ sm _, ?_⟩
  have ne : Q l ≠ 0 := by
    intro he
    simp [he] at ey
  intro t ht
  funext i j
  simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, columns, evaluation]
  refine extend_eq (F := fun t ↦ (Q l).eval t * M t i j)
    (G := fun t ↦ ∑ m, M t i (l.2 m) * (Y m j).eval t)
    ha (finite_setOfPred_isRoot ne) ?_ ht ?_ ?_
  · intro z hz nz
    have hn : minor (M z) l ≠ 0 := by
      intro e
      exact nz (IsRoot.def.mpr (by rw [(H z hz l).2, e, mul_zero]))
    rw [(H z hz l).2, mul_assoc, cramer_columns _ (rk.1 z hz) l hn j i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [Y]
    rw [(H z hz _).2, mul_left_comm]
  · exact (smooth_eval _).continuous.continuousAt.mul ((h i j).smooth t ht).continuousAt
  · exact (ContDiffAt.sum fun m _ ↦
      ((h i (l.2 m)).smooth t ht).mul (smooth_eval (Y m j)).contDiffAt).continuousAt

end Submersion.Interval.Fractions
