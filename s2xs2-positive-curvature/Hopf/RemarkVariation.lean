import Hopf.RemarkGauss

/-!
# Gauss variation for a path of centered charts

The metric, chart derivatives and accelerations in the Gauss data are all
evaluated on the same family. The path parameter and angular variables vary jointly.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Surface (Param eU eV d)

/-- Entries of the metric pulled back to the angular parameter plane. -/
def induced (H : ℝ → E → Form) (Q : ℝ → Param → E) (s : ℝ) :=
  Surface.entry (H s ∘ Q s) (Q s)

/-- Ambient curvature numerator on the two coordinate tangents at the chart center. -/
def graphNum (H : ℝ → E → Form) (Q : ℝ → Param → E) (s : ℝ) : ℝ :=
  curvNum (H s 0) (fderiv ℝ (fderiv ℝ (H s)) 0) (gamma (H s) 0)
    (d eU (Q s) 0) (d eV (Q s) 0)

private theorem smooth_angular_d {Q : ℝ → Param → E}
    (hq : ContDiffAt ℝ ∞ (Function.uncurry Q) (0, 0)) (i : Param) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Param ↦ d i (Q z.1) z.2) (0, 0) := by
  let F (z : ℝ × Param) (y : Param) := Q z.1 y
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) ((0, 0), 0) :=
    hq.comp ((0, 0), 0) (f := fun z : (ℝ × Param) × Param ↦ (z.1.1, z.2)) (by fun_prop)
  exact (hF.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

/-- Smooth dependence of each induced entry on both path and angular variables. -/
theorem smooth_induced {H : ℝ → E → Form} {Q : ℝ → Param → E}
    (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0, 0))
    (hq : ContDiffAt ℝ ∞ (Function.uncurry Q) (0, 0)) (hcenter : Q 0 0 = 0)
    (i j : Param) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Param ↦ induced H Q z.1 i j z.2) (0, 0) := by
  have hm : ContDiffAt ℝ ∞ (Function.uncurry H) (0, Q 0 0) := by
    simpa only [hcenter] using hh
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × Param ↦ H z.1 (Q z.1 z.2)) (0, 0) :=
    hm.comp (0, 0) (f := fun z : ℝ × Param ↦ (z.1, Q z.1 z.2)) (contDiffAt_fst.prodMk hq)
  exact (h.clm_apply (smooth_angular_d hq i)).clm_apply (smooth_angular_d hq j)

/-- Construct the Gauss data of a curvature path from its centered parametrizations. -/
theorem gauss_variation {f D : ℝ → ℝ} {H : ℝ → E → Form} {Q : ℝ → Param → E}
    (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0, 0))
    (hq : ContDiffAt ℝ ∞ (Function.uncurry Q) (0, 0)) (hq₀ : ∀ s, Q s 0 = 0)
    (hreg : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (H s) 0 ∧ (∀ z, Symmetric (H s z)) ∧
      Positive (H s 0) ∧ ContDiffAt ℝ ∞ (Q s) 0)
    (hD : ContDiffAt ℝ ∞ D 0) (hd : D 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), f s * D s = graphNum H Q s)
    (hB : ∀ i j, Surface.accel (H 0) (Q 0) 0 i j = 0)
    (hflat : ∀ i j, induced H Q 0 i j =ᶠ[𝓝 0] fun _ ↦ induced H Q 0 i j 0)
    (hrate : ∀ i j, ∀ᶠ y in 𝓝 0, deriv (fun s ↦ induced H Q s i j y) 0 = 0) :
    GaussVariation f := by
  have hA : ContDiffAt ℝ ∞ (fun s ↦ H s 0) 0 :=
    hh.comp 0 (f := fun s : ℝ ↦ (s, (0 : E))) (by fun_prop)
  refine ⟨{
    x := 0, D := D, A := fun s ↦ H s 0, B := fun s ↦ Surface.accel (H s) (Q s) 0
    I := induced H Q, smoothD := hD, nonzeroD := hd, smoothA := hA
    diffB := ?_, zeroB := hB, smoothI := smooth_induced hh hq (hq₀ 0)
    flatI := hflat, rateI := hrate, gauss := ?_ }⟩
  · intro i j
    have hc : ContDiffAt ℝ ∞ (fun s ↦ fderiv ℝ (H s) 0) 0 :=
      hh.fderiv (g := fun _ ↦ 0) contDiffAt_const (by simp)
    have hg := smooth_christoffel hA hc hreg.self_of_nhds.2.2.1.invertible
    have tangent (u : Param) := (smooth_angular_d hq u).comp 0
      (f := fun s : ℝ ↦ (s, (0 : Param))) (by fun_prop)
    have second := (smooth_angular_d (Q := fun s y ↦ d j (Q s) y) (smooth_angular_d hq j) i).comp
      0 (f := fun s : ℝ ↦ (s, (0 : Param))) (by fun_prop)
    simp only [Surface.accel, hq₀]
    exact (second.add ((hg.clm_apply (tangent i)).clm_apply (tangent j))).differentiableAt (by simp)
  · filter_upwards [he, hreg] with s h ⟨hm, hsym, hpos, hp⟩
    have hg := Surface.gauss (H := H s) (P := Q s) (x := 0)
      (by simpa only [hq₀] using hm) hsym (by simpa only [hq₀] using hpos.invertible) hp eU eV
    exact h.trans (by simpa only [graphNum, induced, hq₀] using hg)

end Hopf.Ambient.Reduction.Auxiliary
