import Hopf.NormalFamily

/-!
# Orthogonal test vectors along moving planes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def gram (A : Metric) (u v : Space) := A u u * A v v - A u v ^ 2

/-- The component of a fixed vector orthogonal to the two generators. -/
def project (A : Metric) (u v n : Space) : Space :=
  n - ((A v v * A u n - A u v * A v n) / gram A u v) • u -
    ((A u u * A v n - A u v * A u n) / gram A u v) • v

theorem project_normal {A : Metric} (hs : sym A) {u v : Space} (n : Space)
    (hg : gram A u v ≠ 0) :
    A u (project A u v n) = 0 ∧ A v (project A u v n) = 0 := by
  simp only [project, map_sub, map_smul, smul_eq_mul, hs v u]
  constructor <;> field_simp <;> unfold gram <;> ring

theorem project_initial {M : Tensor} {x : Param} (h : Adapted M x) (z : Param) :
    project (M (hor x)) (hor eU) (hor eV) (ver z) = ver z := by
  simp [project, h.orthogonal.self_of_nhds]

variable {M : Tensor} {x : Param} {A : ℝ → Metric} {u v : ℝ → Space}

/-- A projected test vector is smooth at the reference plane. On a neighborhood
it is normal for the current metric and differs from the test only by tangent terms. -/
theorem smooth_project (h : Adapted M x) (z : Param)
    (ha : ContDiffAt ℝ ∞ A 0) (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (ha₀ : A 0 = M (hor x)) (hu₀ : u 0 = hor eU) (hv₀ : v 0 = hor eV)
    (hs : ∀ᶠ r in 𝓝 0, sym (A r)) :
    let n := fun r ↦ project (A r) (u r) (v r) (ver z)
    ContDiffAt ℝ ∞ n 0 ∧ n 0 = ver z ∧
      ∀ᶠ r in 𝓝 0, A r (u r) (n r) = 0 ∧ A r (v r) (n r) = 0 := by
  have hg : gram (A 0) (u 0) (v 0) ≠ 0 := by
    rw [ha₀, hu₀, hv₀]
    exact ne_of_eq_of_ne (show gram _ _ _ = _ from h.area) (by norm_num)
  have au := ha.clm_apply hu
  have av := ha.clm_apply hv
  have a := au.clm_apply hu
  have b := au.clm_apply hv
  have c := av.clm_apply hv
  have d := au.clm_apply (contDiffAt_const (c := ver z))
  have e := av.clm_apply (contDiffAt_const (c := ver z))
  have sm : ContDiffAt ℝ ∞ (fun r ↦ gram (A r) (u r) (v r)) 0 :=
    (a.mul c).sub (b.pow 2)
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiffAt_const.sub ((((c.mul d).sub (b.mul e)).div sm hg).smul hu)).sub
      ((((a.mul e).sub (b.mul d)).div sm hg).smul hv)
  · simpa only [ha₀,hu₀,hv₀] using project_initial h z
  · filter_upwards [hs, sm.continuousAt.eventually_ne hg] with r hr hgr
    exact project_normal hr _ hgr

end Hopf.Ambient.Normal
