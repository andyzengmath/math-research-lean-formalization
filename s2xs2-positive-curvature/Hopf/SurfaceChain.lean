import Hopf.SurfaceDiff

/-!
# The second derivative of a composed surface field
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Surface

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X}

theorem d_congr {f g : X → Y} (h : f =ᶠ[𝓝 x] g) (a : X) : d a f x = d a g x :=
  DFunLike.congr_fun h.fderiv_eq a

theorem dd_congr {f g : X → Y} (h : f =ᶠ[𝓝 x] g) (a b : X) :
    d a (d b f) x = d a (d b g) x :=
  d_congr (h.eventuallyEq_nhds.mono fun _ h' ↦ d_congr h' b) a

theorem d_chain {P : X → Y} {A : Y → Z}
    (hA : DifferentiableAt ℝ A (P x)) (hP : DifferentiableAt ℝ P x) (a : X) :
    d a (A ∘ P) x = fderiv ℝ A (P x) (d a P x) :=
  DFunLike.congr_fun (fderiv_comp x hA hP) a

theorem eventually_diff {f : X → Y} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

theorem dd_chain {P : X → Y} {A : Y → Z}
    (hA : ContDiffAt ℝ ∞ A (P x)) (hP : ContDiffAt ℝ ∞ P x) (a b : X) :
    d a (d b (A ∘ P)) x =
      fderiv ℝ (fderiv ℝ A) (P x) (d a P x) (d b P x) +
        fderiv ℝ A (P x) (d a (d b P) x) := by
  have eq : d b (A ∘ P) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ A (P y) (d b P y) := by
    filter_upwards [eventually_diff hP, hP.continuousAt.eventually (eventually_diff hA)] with y hy h
    exact d_chain h hy b
  have h := (hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have r := (h.hasFDerivAt.comp x (hP.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((smooth_d hP b).differentiableAt (by simp)).hasFDerivAt
  apply (d_congr eq a).trans
  apply (DFunLike.congr_fun r.fderiv a).trans
  simp [d, add_comm]

theorem d_triple {P : X → Y} (hp : ContDiffAt ℝ ∞ P x) (a b c : X) :
    d a (d b (d c P)) x = d a (d c (d b P)) x := by
  apply d_congr
  filter_upwards [(hp.of_le (show 2 ≤ ∞ by simp)).eventually (by simp)] with y hy
  have eval (i j : X) :
      d i (d j P) y = fderiv ℝ (fderiv ℝ P) y i j := by
    have h := hy.fderiv_right (m := 1) (by norm_num)
    have r := (h.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const j y)
    exact (DFunLike.congr_fun r.fderiv i).trans (by simp)
  rw [eval, eval]
  exact hy.isSymmSndFDerivAt (by simp) b c

end Hopf.Ambient.Surface
