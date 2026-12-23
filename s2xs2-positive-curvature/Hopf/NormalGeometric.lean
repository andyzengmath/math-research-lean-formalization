import Hopf.NormalRiemann
import Hopf.NormalCoordinate
import Hopf.NormalProjected

/-!
# The curvature of the Levi-Civita connection on a chart
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- Twice sectional curvature computed directly from the curvature commutator. -/
def F (M : Tensor) (x : Param) (v : Motion) : ℝ :=
  let p := point x v
  let i := side v eU
  let j := side v eV
  2 * M p (riemann M p i j j) i / gram (M p) i j

def path (M P Q : Tensor) (x : Param) (s : Change) : ℝ :=
  F (varied M P Q s.2) x s.1

def planeHessian (M : Tensor) (x : Param) : Hessian := fderiv ℝ (fderiv ℝ (F M x)) 0

variable {M P Q : Tensor} {x : Param}

private theorem Regular.around (h : Regular M x) :
    ∀ᶠ s : Change in 𝓝 0, (∀ᶠ y in 𝓝 (point x s.1), ContDiffAt ℝ ∞ M y) ∧
      ∀ᶠ y in 𝓝 (point x s.1), sym (M y) := by
  have c : Continuous (fun s : Change ↦ point x s.1) := by unfold point; fun_prop
  exact (c.continuousAt (x := 0)).eventually
    (by simpa only [Prod.fst_zero, point_zero] using
      h.smooth.eventually_nhds.and h.symmetric.eventually_nhds)

theorem path_eq (h : Adapted M x) (hp : Regular P x) (hq : Regular Q x) :
    path M P Q x =ᶠ[𝓝 0] curvature M P Q x := by
  filter_upwards [h.around, hp.around, hq.around, normal_regime h hp hq,
    curvature_eq h.toRegular hp hq] with s hm h₁ h₂ hr hc
  have sm : ∀ᶠ y in 𝓝 (point x s.1), ContDiffAt ℝ ∞ (varied M P Q s.2) y := by
    filter_upwards [hm.1, h₁.1, h₂.1] with y hy hw hz
    exact (hy.add (hw.const_smul s.2)).add (hz.const_smul (s.2^2))
  have hs : ∀ᶠ y in 𝓝 (point x s.1), sym (varied M P Q s.2 y) := by
    filter_upwards [hm.2, h₁.2, h₂.2] with y hy hw hz
    exact perturb_sym hy hw hz s.2
  have hi : (varied M P Q s.2 (point x s.1)).IsInvertible := hr.1
  rw [hc]
  simp only [path, F, gram, riemann_numerator sm hs hi, coordinate]

private theorem derivative_germ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {p : X} (he : f =ᶠ[𝓝 p] g) :
    fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p := by
  have h : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ g :=
    he.eventuallyEq_nhds.mono fun _ h' ↦ h'.fderiv_eq
  exact h.fderiv_eq

theorem Adapted.planeHessian_eq (h : Adapted M x) : planeHessian M x = H M x := by
  have z := (tangentZero_zero x).toRegular
  have c : Continuous (fun v : Motion ↦ (v,(0 : ℝ))) := continuous_id.prodMk continuous_const
  apply derivative_germ (f := F M x) (g := along M x)
  have hv : varied M 0 0 0 = M := by funext p; simp [varied]
  filter_upwards [(c.tendsto 0).eventually (path_eq h z z)] with v he
  simpa only [path, hv, along] using he

theorem taylor_germ {f g : Change → ℝ} (he : f =ᶠ[𝓝 0] g) :
    taylor f = taylor g := by
  funext s
  rw [taylor, taylor, he.eq_of_nhds, derivative_germ he, he.fderiv_eq]

end Hopf.Ambient.Normal
