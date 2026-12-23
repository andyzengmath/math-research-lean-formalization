import Hopf.RemarkRegular
import Hopf.Compact

/-!
# Smoothness and positivity of the auxiliary charts
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric

variable {g : Auxiliary.Field}

theorem chartOf_apply (s : ℝ) (p z u v : E) :
    chartOf g s p z u v =
      g s (position p z) (velocity p z u) (velocity p z v) +
        1/3 * dot6 (radial p u) (radial p v) := rfl

theorem Regular.smooth_chart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {s : X → ℝ} {p z : X → E} (hg : Regular g) (hs : ContDiffAt ℝ ∞ s x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) (hu : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ chartOf g (s y) (p y) (z y)) x := by
  have hq : ContDiffAt ℝ ∞ (fun y ↦ position (p y) (z y)) x :=
    Ambient.smooth_chart hp (smooth_proj hp hz)
  have hqu : unitSphereProduct (position (p x) (z x)) :=
    chart_unit _ _ hu (proj_tangent hu _)
  have hm := (hg.smooth (s x) _ hqu).comp x (hs.prodMk hq)
  apply smooth_operator
  apply smooth_operator
  simp only [chartOf_apply]
  have hv := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (x, (0 : E)))
  have h₁ := (smooth_radial hp.fst' hv).fst' (y := (0 : E))
  have h₂ := smooth_radial hp.fst'.fst' (contDiffAt_snd (p := ((x, (0 : E)), (0 : E))))
  exact ((hm.fst'.fst'.clm_apply (smooth_velocity hp.fst' hz.fst' hv).fst').clm_apply
    (smooth_velocity hp.fst'.fst' hz.fst'.fst' contDiffAt_snd)).add
    (contDiffAt_const.mul ((smooth_dot h₁.fst h₂.fst).add (smooth_dot h₁.snd h₂.snd)))

theorem Regular.chart_smooth (hg : Regular g) (s : ℝ) (p : E) (hp : unitSphereProduct p) :
    ContDiff ℝ ∞ (chartOf g s p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    hg.smooth_chart contDiffAt_const contDiffAt_const contDiffAt_id hp

theorem Regular.chart_symm (hg : Regular g) (s : ℝ) (p : E) (hp : unitSphereProduct p)
    (z : E) : Symmetric (chartOf g s p z) := by
  intro u v
  have hq : unitSphereProduct (position p z) := chart_unit _ _ hp (proj_tangent hp _)
  rw [chartOf_apply, hg.symm s _ hq, dot6_comm, chartOf_apply]

/-- One parameter interval gives positive definite forms at every chart center. -/
theorem Regular.positive (hg : Regular g) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, |s| < b → ∀ p : E, unitSphereProduct p →
      Positive (chartOf g s p 0) := by
  let F := fun (s _ : ℝ) (p u v : E) ↦ chartOf g s p 0 u v
  refine (uniform_positive F ?_ ?_ ?_).imp fun b ⟨hb, h⟩ ↦
    ⟨hb, fun s hs p hp ↦ h s 0 hs (by simpa using hb) p hp⟩
  · intro p _ u hu
    change 0 < chartOf g 0 p 0 u u
    rw [chartOf_zero hg.zero]
    exact mul_pos (by norm_num : (0 : ℝ) < 1/2) (centered_pos (by norm_num) p u hu)
  · intro s _ p _ c u
    let A := chartOf g s p 0
    change A (c • u) (c • u) = c ^ 2 * A u u
    rw [map_smul A c u]
    change c * (A u (c • u)) = _
    rw [map_smul, smul_eq_mul, sq, mul_assoc]
  · intro p hp u
    let x : (ℝ × ℝ) × E × E := ((0, 0), p, u)
    have hs := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := x)
    have hv := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := x)
    exact (((hg.smooth_chart hs.fst hv.fst contDiffAt_const hp).clm_apply hv.snd).clm_apply
      hv.snd).continuousAt

end Hopf.Ambient.Reduction.Auxiliary
