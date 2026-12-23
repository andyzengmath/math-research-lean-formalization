import Hopf.SurfaceEntry

/-!
# The sectional numerator from the induced metric and the acceleration

We first work in a linear chart. The Hessian of the parametrization
combines with the ambient connection to give the three accelerations.
Third derivatives cancel by symmetry.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Surface

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def curl (u v : X) (F : X → X → X → ℝ) (x : X) : ℝ :=
  d v (d v (F u u)) x + d u (d u (F v v)) x - 2 * d u (d v (F u v)) x

def bend (A : Form) (B : X → X → E) (u v : X) : ℝ :=
  A (B u v) (B u v) - A (B u u) (B v v)

def accel (H : E → Form) (P : X → E) (x i j : X) : E :=
  d i (d j P) x + gamma H (P x) (d i P x) (d j P x)

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

private theorem pair_accel {A : Form} (ha : A.IsInvertible) (sym : Symmetric A)
    (C : MetricDerivative) (x y i j k l : E) :
    A (x + christoffel A C i j) (y + christoffel A C k l) =
      A x y + lower C i j y + lower C k l x + A (christoffel A C i j) (christoffel A C k l) := by
  simp only [map_add, add_apply]
  have e := congrArg (fun f : Covector ↦ f y) (christoffel_lower ha C i j)
  have f := congrArg (fun f : Covector ↦ f x) (christoffel_lower ha C k l)
  rw [sym x (christoffel _ _ _ _), show A (christoffel A C i j) y = _ from e,
    show A (christoffel A C k l) x = _ from f]
  ring

private theorem hessian_symm {H : E → Form} {z : E} (h : ContDiffAt ℝ ∞ H z)
    (hs : ∀ y, Symmetric (H y)) (i j : E) :
    Symmetric (fderiv ℝ (fderiv ℝ H) z i j) := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  intro u v
  have ev (a b : E) : d i (fun q ↦ fderiv ℝ H q j a b) z =
      fderiv ℝ (fderiv ℝ H) z i j a b := by
    have e := hd.hasFDerivAt.clm_apply (hasFDerivAt_const j z)
    have f := (e.clm_apply (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
    exact (DFunLike.congr_fun f.fderiv i).trans (by simp)
  rw [← ev, ← ev]
  exact d_congr ((eventually_diff h).mono fun _ hc ↦ derivative_symm hc hs j u v) i

private def secondEntry (A : Form) (C : MetricDerivative) (D : MetricHessian)
    (a b c i j ai aj bi bj abi abj : E) : ℝ :=
  (D a b + C c) i j +
    C b ai j + C b i aj +
    (C a bi j + A abi j + A bi aj) +
    (C a i bj + A ai bj + A i abj)

set_option maxHeartbeats 600000 in
private theorem gauss_algebra (A : Form) (C : MetricDerivative) (D : MetricHessian)
    (hs : Symmetric A) (hc : ∀ v, Symmetric (C v)) (hd : ∀ v w, Symmetric (D v w))
    (hi : A.IsInvertible) (a b c m e l n : E) (h : D b a = D a b) :
    curvNum A D (christoffel A C) a b =
      -(secondEntry A C D b b e a a m m m m n n +
        secondEntry A C D a a c b b m m m m l l -
        2 * secondEntry A C D a b m a b c m m e l n) / 2 +
      (A (m + christoffel A C a b) (m + christoffel A C a b) -
        A (c + christoffel A C a a) (e + christoffel A C b b)) := by
  simp only [curvNum, secondEntry, pair_accel hi hs, add_apply, lower_apply, h]
  simp only [hs n a, hs l b, hc a b m, hc b a m, hc b b c, hc a a e,
    hd a b b a]
  ring

private theorem second_entry {H : E → Form} {P : X → E} {x : X}
    (hH : ContDiffAt ℝ ∞ H (P x)) (hp : ContDiffAt ℝ ∞ P x) (a b i j : X) :
    d a (d b (entry (H ∘ P) P i j)) x =
      secondEntry (H (P x)) (fderiv ℝ H (P x)) (fderiv ℝ (fderiv ℝ H) (P x))
        (d a P x) (d b P x) (d a (d b P) x) (d i P x) (d j P x)
        (d a (d i P) x) (d a (d j P) x) (d b (d i P) x) (d b (d j P) x)
        (d a (d b (d i P)) x) (d a (d b (d j P)) x) := by
  rw [d2_entry (hH.comp x hp) hp, dd_chain hH hp]
  have h := d_chain (hH.differentiableAt (by simp)) (hp.differentiableAt (by simp))
  rw [h, h]
  rfl

/-- Exact Gauss identity, with both tangent and normal parts of the acceleration. -/
theorem gauss {H : E → Form} {P : X → E} {x : X}
    (hH : ContDiffAt ℝ ∞ H (P x)) (hs : ∀ y, Symmetric (H y))
    (hinv : (H (P x)).IsInvertible) (hp : ContDiffAt ℝ ∞ P x) (u v : X) :
    curvNum (H (P x)) (fderiv ℝ (fderiv ℝ H) (P x)) (gamma H (P x)) (d u P x) (d v P x) =
      -curl u v (entry (H ∘ P) P) x / 2 + bend (H (P x)) (accel H P x) u v := by
  have trip : d u (d v (d v P)) x = d v (d v (d u P)) x := by
    rw [d_comm (smooth_d hp v) u v, d_triple hp v u v]
  unfold curl bend accel gamma
  rw [second_entry hH hp, second_entry hH hp, second_entry hH hp, d_comm hp v u,
    d_triple hp u v u, trip]
  exact gauss_algebra _ _ _ (hs _) (derivative_symm (hH.differentiableAt (by simp)) hs)
    (hessian_symm hH hs) hinv _ _ _ _ _ _ _ (hH.isSymmSndFDerivAt (by simp) _ _)

end Hopf.Ambient.Surface
