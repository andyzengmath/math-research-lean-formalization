import Hopf.NormalRates
import Hopf.SurfaceRates

/-!
# Interchange of angular and transverse derivatives
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M : Tensor} {x : Param}

theorem Regular.onTorus (h : Regular M x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ M (hor y) :=
  hor.continuous.continuousAt.eventually h.smooth

private theorem smooth_family (h : Regular M x) (a b : Motion) (i j : Param) :
    ContDiffAt ℝ ∞
      (Function.uncurry fun s y ↦ inducedEntry M x (combine a b s) i j y) (0,x) := by
  let pts := fun z : Param × Param ↦ graph x (combine a b z.1) z.2
  have hp : ContDiffAt ℝ ∞ pts (0,x) := by
    unfold pts graph affine incline
    simp only [combine_apply]
    fun_prop
  have hm : ContDiffAt ℝ ∞ M (pts (0,x)) := by simpa [pts] using h.smooth.self_of_nhds
  have hi (k : Param) :
      ContDiffAt ℝ ∞ (fun z : Param × Param ↦ side (combine a b z.1) k) (0,x) := by
    simp only [side_combine]
    exact contDiffAt_const.add ((combine _ _).contDiff.contDiffAt.comp _ contDiffAt_fst)
  exact ((hm.comp (0,x) hp).clm_apply (hi i)).clm_apply (hi j)

private theorem diff_angular_entry (h : Regular M x) (a b : Motion) (i j k l : Param) :
    d eU (fun s ↦ d k (d l (inducedEntry M x (combine a b s) i j)) x) 0 =
      d k (d l (firstEntry M (affine x a) i j)) x := by
  rw [d_dd_swap (smooth_family h a b i j)]
  exact dd_congr (h.onTorus.mono fun _ hy ↦ diff_inducedEntry hy x i j a b) k l

private theorem mixed_angular_entry (h : Regular M x) (a b : Motion) (i j k l : Param) :
    d eU (d eV (fun s ↦ d k (d l (inducedEntry M x (combine a b s) i j)) x)) 0 =
      d k (d l (bothEntry M (affine x a) (affine x b) i j)) x := by
  rw [dd_swap (smooth_family h a b i j)]
  exact dd_congr (h.onTorus.mono fun _ hy ↦ mixed_inducedEntry hy x i j a b) k l

private theorem smooth_angular_entry (h : Regular M x) (a b : Motion) (i j k l : Param) :
    ContDiffAt ℝ ∞ (fun s ↦ d k (d l (inducedEntry M x (combine a b s) i j)) x) 0 :=
  (smooth_dd_right (smooth_family h a b i j) k l).comp 0
    (f := fun s ↦ (s,x)) (contDiffAt_id.prodMk contDiffAt_const)

theorem Regular.diff_angularTerm (h : Regular M x) (a : Motion) :
    d a (angularTerm M x) 0 = traceCurl (firstEntry M (affine x a)) x := by
  have r := diff_slice h.smooth_angularTerm (combine a 0) eU
  rw [combine_u] at r
  have sm (i j k l : Param) := (smooth_angular_entry h a 0 i j k l).differentiableAt (by simp)
  rw [← r]
  simp only [Function.comp_def, angularTerm, traceCurl, angularCurl]
  rw [d_sub ((sm eU eU eV eV).fun_add (sm eV eV eU eU))
    ((sm eU eV eU eV).const_mul 2), d_add (sm eU eU eV eV) (sm eV eV eU eU),
    d_scale (sm eU eV eU eV)]
  simp only [diff_angular_entry h]

theorem Regular.mixed_angularTerm (h : Regular M x) (a b : Motion) :
    d a (d b (angularTerm M x)) 0 =
      traceCurl (bothEntry M (affine x a) (affine x b)) x := by
  have r := mixed_slice h.smooth_angularTerm (combine a b) eU eV
  rw [combine_u, combine_v] at r
  have sm := smooth_angular_entry h a b
  rw [← r]
  simp only [Function.comp_def, angularTerm, traceCurl, angularCurl]
  rw [dd_sub ((sm eU eU eV eV).add (sm eV eV eU eU))
    (contDiffAt_const.mul (sm eU eV eU eV)), dd_add (sm eU eU eV eV) (sm eV eV eU eU),
    dd_scale (sm eU eV eU eV)]
  simp only [mixed_angular_entry h]

end Hopf.Ambient.Normal
