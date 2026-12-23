import Hopf.NormalVelocity

/-!
# Lowered acceleration of a normal graph

The graph has the same point and first derivatives as its affine first jet.
Its second angular derivative gives the remaining normal metric term.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def immersion (f : Param → Param) (r : ℝ) (y : Param) : Space :=
  hor y + ver (r • f y)

def lowerGraph (M : Tensor) (f : Param → Param) (x i j : Param) (r : ℝ) : Dual :=
  let P := immersion f r
  M (P x) (d i (d j P) x) + lowered (d i P x) (d j P x) (fderiv ℝ M (P x))

variable {M : Tensor} {f : Param → Param} {x : Param}

theorem immersion_eq_point (f : Param → Param) (x : Param) (r : ℝ) :
    immersion f r x = point x (r • jet f x) := rfl

theorem incline_jet (f : Param → Param) (x i : Param) : incline (jet f x) i = d i f x := by
  have hi : i.1 • eU + i.2 • eV = i := by ext <;> simp [eU, eV]
  simpa [incline, combine_apply, jet, d] using congrArg (fderiv ℝ f x) hi

theorem d_immersion (hf : DifferentiableAt ℝ f x) (r : ℝ) (i : Param) :
    d i (immersion f r) x = hor i + ver (r • d i f x) := by
  have h := ver.hasFDerivAt.comp x (hf.hasFDerivAt.const_smul r)
  exact DFunLike.congr_fun (hor.hasFDerivAt.add h).fderiv i

theorem dd_immersion (hf : ContDiffAt ℝ ∞ f x) (r : ℝ) (i j : Param) :
    d i (d j (immersion f r)) x = ver (r • d i (d j f) x) := by
  have he := (eventually_diff hf).mono fun _ hy ↦ d_immersion hy r j
  rw [d_congr he]
  have hd := ((smooth_d hf j).differentiableAt (by simp)).hasFDerivAt
  have h := ver.hasFDerivAt.comp x (hd.const_smul r)
  exact DFunLike.congr_fun (h.const_add (hor j)).fderiv i

private theorem side_smul_jet (r : ℝ) (i : Param) :
    side (r • jet f x) i = hor i + ver (r • d i f x) := by
  rw [← incline_jet f x i]
  simp only [side, incline, combine_apply, Prod.smul_snd, Prod.smul_fst, smul_add]
  congr 2
  module

theorem lowerGraph_eq (hf : ContDiffAt ℝ ∞ f x) (i j : Param) (r : ℝ) :
    lowerGraph M f x i j r =
      r • M (point x (r • jet f x)) (ver (d i (d j f) x)) +
        christ M x i j (r • jet f x) := by
  simp only [lowerGraph, dd_immersion hf, d_immersion (hf.differentiableAt (by simp)),
    immersion_eq_point, map_smul, christ, side_smul_jet]

private theorem christ_ray (h : Regular M x) (v : Motion) (i j : Param) :
    HasDerivAt (fun r : ℝ ↦ christ M x i j (r • v)) (d v (christ M x i j) 0) 0 := by
  have hr : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hc := ((h.smooth_christ i j).differentiableAt (by simp)).hasFDerivAt
  exact hc.comp_hasDerivAt_of_eq 0 hr (by simp)

private theorem point_ray (x : Param) (v : Motion) :
    DifferentiableAt ℝ (fun r : ℝ ↦ point x (r • v)) 0 := by
  have hr := ((hasDerivAt_id' (0 : ℝ)).smul_const v.1).differentiableAt
  exact (ver.differentiableAt.comp 0 hr).const_add (hor x)

private theorem metric_ray_base (h : Regular M x) (v : Motion) :
    DifferentiableAt ℝ (fun r : ℝ ↦ M (point x (r • v))) 0 := by
  have hm := h.smooth.self_of_nhds.differentiableAt (by simp)
  have hp : point x ((0 : ℝ) • v) = hor x := by simp
  rw [← hp] at hm
  exact hm.comp (f := fun r : ℝ ↦ point x (r • v)) 0 (point_ray x v)

private theorem metric_ray (h : Regular M x) (v : Motion) (a : Space)
    {n : ℝ → Space} (hn : DifferentiableAt ℝ n 0) :
    DifferentiableAt ℝ (fun r : ℝ ↦ M (point x (r • v)) a (n r)) 0 := by
  have ha : DifferentiableAt ℝ (fun r : ℝ ↦ M (point x (r • v)) a) 0 :=
    (metric_ray_base h v).clm_apply (differentiableAt_const (c := a))
  exact ha.clm_apply hn

private theorem jacobi_jet (i j z : Param) :
    M (hor x) (ver (d i (d j f) x)) (ver z) +
      jacobi (coeff M) (affine x (jet f x)) x i j z = jacobi (coeff M) f x i j z := by
  simp only [jacobi, d_affine, affine_center, incline_jet, add_apply]
  simp [d, jet, B_apply, add_assoc]

/-- At the adapted torus the lowered acceleration vanishes, so the velocity of the
test vector contributes nothing to the first variation. -/
theorem Adapted.hasDerivAt_lowerGraph (h : Adapted M x)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (i j z : Param)
    {n : ℝ → Space} (hn : DifferentiableAt ℝ n 0) (hn₀ : n 0 = ver z) :
    HasDerivAt (fun r ↦ lowerGraph M f x i j r (n r)) (jacobi (coeff M) f x i j z) 0 := by
  let v := jet f x
  let a := ver (d i (d j f) x)
  have he := metric_ray h.toRegular v a hn
  have hc := (christ_ray h.toRegular v i j).clm_apply hn.hasDerivAt
  simp only [lowerGraph_eq hf.self_of_nhds, add_apply, smul_apply, smul_eq_mul]
  apply (((hasDerivAt_id' (0 : ℝ)).mul he.hasDerivAt).add hc).congr_deriv
  have hv := DFunLike.congr_fun (h.christ_vertical v i j) z
  simp only [ContinuousLinearMap.comp_apply] at hv
  simpa [h.christ_zero, hn₀, hv] using! jacobi_jet (M := M) (f := f) (x := x) i j z

end Hopf.Ambient.Normal
