import Hopf.AngularHessian
import Hopf.NormalConnection
import Hopf.CodazziAlgebra
import Hopf.SlopeDifferential
import Hopf.AngularGraph
import Hopf.SlopeNumerator
import Hopf.ResponseRegularity

/-!
# The mixed column of the curvature numerator

Differentiate the quadratic time response of the numerator in the angular
basis. The background connection vanishes on pairs of angular vectors.
Its mixed entries supply the two connection corrections to the derivatives
of the lowered symbols.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem block_symm (p y : E) : Symmetric (timeBlock 0 p y) := by
  intro u v
  simp only [timeBlock, add_apply, smul_apply, sub_apply, chartMetric_symm 1 0 p y u v,
    chartMetric_symm 0 0 p y u v, chartMetric_symm (-1) 0 p y u v, chartMetric_symm 2 0 p y u v]

attribute [local irreducible] timeBlock chartMetric gamma lower

private theorem hessian_symm {p : E} (hp : unitSphereProduct p) (i j : E) :
    Symmetric (fderiv ℝ (fderiv ℝ (timeBlock 0 p)) 0 i j) := by
  let B := timeBlock 0 p
  let T := fun y ↦ fderiv ℝ B y j
  have s := timeBlock_smooth 0 hp
  have d := (s.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
  have h := d.hasFDerivAt.clm_apply (hasFDerivAt_const j 0)
  have sym : ∀ y, Symmetric (T y) := fun y ↦
    derivative_symm (s.differentiable (by simp) y) (block_symm p) j
  have e := derivative_symm h.differentiableAt sym i
  rw [h.fderiv] at e
  simpa only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add] using e

private theorem lower_flip {K : MetricDerivative} (sym : ∀ w, Symmetric (K w)) (u v : E) :
    lower K v u = lower K u v := by
  apply ContinuousLinearMap.ext
  intro w
  rw [lower_apply, lower_apply, sym w v u, add_comm (K v u w)]

/-- Both ordered alternating derivatives with one axial input. -/
theorem alternating_columns {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    let p := z.1
    let m := z.2
    let C := dot p.1 p.2
    let S := dot m (cross p.1 p.2)
    let μ := dot eA m
    let ν := dot eB m
    let K := fderiv ℝ (timeBlock 0 p) 0
    let H := fderiv ℝ (fderiv ℝ (timeBlock 0 p)) 0
    let R := gamma (chartMetric 0 0 p) 0
    let u := torusU p m
    let v := torusV p m
    let w := axial m r s
    alternating K H R u v w = altU C S μ ν r s ∧
      alternating K H R v u w = altV C S μ ν r s := by
  let u := torusU z.1 z.2
  let v := torusV z.1 z.2
  let w := axial z.2 r s
  let R := gamma (chartMetric 0 0 z.1) 0
  have hk := derivative_symm ((timeBlock_smooth 0 hz.1).differentiable (by simp) 0)
    (block_symm z.1)
  obtain ⟨a, b, c, d⟩ := angular_hessian hz r s
  obtain ⟨e, f, g, h⟩ := normal_connection hz r s
  have x := lower_rows hz (R u w)
  have y := lower_rows hz (R v w)
  dsimp only [alternating]
  constructor
  · rw [a, d, y.2.1, x.2.2, g, h, e, f]
    rfl
  · rw [lower_flip (hessian_symm hz.1 u) u v, lower_flip hk u v, c, b,
      x.2.1, y.1, e, f, g, h]
    rfl

theorem timeNumerator_deriv {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    let x := angleGraph z hz α β γ δ
    HasDerivAt (fun s ↦ timeNumerator 0 z.1 (x s).u (x s).v)
      (Slope.mixed C S (dot eA z.2) (dot eB z.2) α β γ δ / 4) 0 := by
  let p := z.1
  let m := z.2
  let B := timeBlock 0 p
  let u := torusU p m
  let v := torusV p m
  have sm := timeBlock_smooth 0 hz.1
  have hk := derivative_symm (sm.differentiable (by simp) 0) (block_symm p)
  have hs := (sm.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp)
  have tor := torus_gamma p m hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have h := numeratorChange_deriv (B 0) _ _ (connection p) u v
    (stepU m α β γ δ) (stepV m α β γ δ) hk (hessian_symm hz.1) hs
    (connection_symm hz.1) (tor u u (.inl rfl) (.inl rfl)) (tor v v (.inr rfl) (.inr rfl))
    (tor u v (.inl rfl) (.inr rfl))
  obtain ⟨lo, hi⟩ := Slope.bounds hz
  apply h.congr_deriv
  dsimp only [u, v, p, m, stepU, stepV, connection]
  rw [(alternating_columns hz _ _).1, (alternating_columns hz _ _).2]
  exact mixed_algebra lo hi _ _ _ _ _ _ _

end Hopf.Ambient.Deformation
