module

public import GlobalResolutions.AffineBoundary
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Root coordinates for the strict affine nerve

We allow all orders of the vertices, with the opposite orientation for a
reversed triangle. A choice of root recovers every edge and triangle.
The real tetrahedron equation is retained even if all boundaries are
identity arrows.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

/-- Normalized vertex, edge, triangle and tetrahedron data. -/
@[ext] structure Nerve (V : Type*) where
  vertex : V → Plane
  edge : V → V → PosAff
  label : V → V → V → ℝ
  unit : ∀ i, edge i i = 1
  zero : ∀ i j, label i i j = 0
  skew : ∀ i j k, label i k j = -label i j k
  target : ∀ i j, edge i j • vertex i = vertex j
  triangle : ∀ i j k, edge i k = edge j k * edge i j * boundary (vertex i) (label i j k)
  tetra : ∀ i j k l, label j k l = label i j k + label i k l - label i j l

/-- Rooted edges and rooted triangle labels in a redundant notation.
The edge at the root and pairs containing the root are fixed. -/
@[ext] structure RootData {V : Type*} (r : V) where
  base : Plane
  arrow : V → PosAff
  pair : V → V → ℝ
  unit : arrow r = 1
  zero : ∀ j, pair r j = 0
  skew : ∀ i j, pair j i = -pair i j

variable {V W X : Type*} {r : V}

namespace Nerve

/-- In particular, faces and degeneracies are just reindexing. -/
def pull (S : Nerve V) (f : W → V) : Nerve W where
  vertex i := S.vertex (f i)
  edge i j := S.edge (f i) (f j)
  label i j k := S.label (f i) (f j) (f k)
  unit i := S.unit (f i)
  zero i j := S.zero (f i) (f j)
  skew i j k := S.skew (f i) (f j) (f k)
  target i j := S.target (f i) (f j)
  triangle i j k := S.triangle (f i) (f j) (f k)
  tetra i j k l := S.tetra (f i) (f j) (f k) (f l)

theorem pull_id (S : Nerve V) : S.pull id = S := rfl

theorem pull_comp (S : Nerve V) (f : W → V) (g : X → W) :
    (S.pull f).pull g = S.pull (f ∘ g) := rfl

def root (S : Nerve V) (r : V) : RootData r where
  base := S.vertex r
  arrow := S.edge r
  pair := S.label r
  unit := S.unit r
  zero := S.zero r
  skew := S.skew r

theorem recover_edge (S : Nerve V) (r i j : V) :
    S.edge r j * boundary (S.vertex r) (-S.label r i j) * (S.edge r i)⁻¹ = S.edge i j := by
  rw [S.triangle r i j, boundary_neg, mul_inv_cancel_right, mul_inv_cancel_right]

end Nerve

namespace RootData

theorem diagonal (R : RootData r) (i : V) : R.pair i i = 0 := by
  linarith [R.skew i i]

private theorem compose (m : Plane) (a b c : PosAff) (u v : ℝ) :
    a * boundary m u * b⁻¹ * (b * boundary m v * c⁻¹) =
      a * boundary m (u + v) * c⁻¹ := by
  simp only [boundary_add, mul_assoc, inv_mul_cancel_left]

private theorem move (m : Plane) (a b : PosAff) (u v : ℝ) :
    a * boundary m u * b⁻¹ * boundary (b • m) v =
      a * boundary m (u + v) * b⁻¹ := by
  rw [mul_assoc _ b⁻¹ _, boundary_slide b⁻¹, inv_smul_smul, boundary_add]
  simp only [mul_assoc]

/-- Reconstruction places the negative rooted label at the source. -/
def simplex (R : RootData r) : Nerve V where
  vertex i := R.arrow i • R.base
  edge i j := R.arrow j * boundary R.base (-R.pair i j) * (R.arrow i)⁻¹
  label i j k := R.pair i j + R.pair j k - R.pair i k
  unit i := by rw [R.diagonal, neg_zero, boundary_zero, mul_one, mul_inv_cancel]
  zero i j := by rw [R.diagonal, zero_add, sub_self]
  skew i j k := by rw [R.skew j k]; ring
  target i j := by rw [mul_smul, inv_smul_smul, mul_smul, boundary_fixes]
  triangle i j k := by
    rw [compose, move]
    rw [show -R.pair j k + -R.pair i j + (R.pair i j + R.pair j k - R.pair i k) =
      -R.pair i k by ring]
  tetra i j k l := by ring

@[simp] theorem root_simplex (R : RootData r) : R.simplex.root r = R := by
  apply RootData.ext
  · change R.arrow r • R.base = R.base
    rw [R.unit, one_smul]
  · funext i
    change R.arrow i * boundary R.base (-R.pair r i) * (R.arrow r)⁻¹ = R.arrow i
    rw [R.zero, neg_zero, boundary_zero, R.unit, inv_one, mul_one, mul_one]
  · funext i j
    change R.pair r i + R.pair i j - R.pair r j = R.pair i j
    rw [R.zero, R.zero, zero_add, sub_zero]

end RootData

namespace Nerve

@[simp] theorem simplex_root (S : Nerve V) (r : V) : (S.root r).simplex = S := by
  apply Nerve.ext
  · funext i
    exact S.target r i
  · funext i j
    exact S.recover_edge r i j
  · funext i j k
    exact (S.tetra r i j k).symm

def rootEquiv (r : V) : Nerve V ≃ RootData r where
  toFun S := S.root r
  invFun R := R.simplex
  left_inv S := S.simplex_root r
  right_inv R := R.root_simplex

end Nerve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of all components of a family of simplices. -/
structure Nerve.Smooth (S : E → Nerve V) : Prop where
  vertex : ∀ i, ContDiff ℝ ∞ (fun t => (S t).vertex i)
  edge : ∀ i j, PosAff.Smooth (fun t => (S t).edge i j)
  label : ∀ i j k, ContDiff ℝ ∞ (fun t => (S t).label i j k)

structure RootData.Smooth (R : E → RootData r) : Prop where
  base : ContDiff ℝ ∞ (fun t => (R t).base)
  arrow : ∀ i, PosAff.Smooth (fun t => (R t).arrow i)
  pair : ∀ i j, ContDiff ℝ ∞ (fun t => (R t).pair i j)

theorem Nerve.Smooth.pull {S : E → Nerve V} (h : Nerve.Smooth S) (f : W → V) :
    Nerve.Smooth (fun t => (S t).pull f) :=
  ⟨fun i => h.vertex (f i), fun i j => h.edge (f i) (f j),
    fun i j k => h.label (f i) (f j) (f k)⟩

theorem Nerve.Smooth.root {S : E → Nerve V} (h : Nerve.Smooth S) (r : V) :
    RootData.Smooth (fun t => (S t).root r) :=
  ⟨h.vertex r, h.edge r, h.label r⟩

theorem RootData.Smooth.simplex {R : E → RootData r} (h : RootData.Smooth R) :
    Nerve.Smooth (fun t => (R t).simplex) where
  vertex i := (h.arrow i).act h.base
  edge i j := ((h.arrow j).mul (smooth_boundary h.base (h.pair i j).neg)).mul (h.arrow i).inv
  label i j k := ((h.pair i j).add (h.pair j k)).sub (h.pair i k)

theorem Nerve.smooth_iff_root (S : E → Nerve V) (r : V) :
    Nerve.Smooth S ↔ RootData.Smooth (fun t => (S t).root r) := by
  refine ⟨fun h => h.root r, fun h => ?_⟩
  simpa only [simplex_root] using h.simplex

end GlobalResolutions.Affine
