import Hopf.NormalProjection
import Hopf.NormalTaylor

/-!
# The metric derivative after normal projection
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P Q : Tensor} {x : Param}

theorem perturb_sym {A B C : Metric} (h : sym A) (p : sym B) (q : sym C) (r : ℝ) :
    sym (A + r • B + r^2 • C) := by
  intro u v
  simp only [add_apply, smul_apply, h u v, p u v, q u v]

theorem normal_regime (h : Adapted M x) (hp : Regular P x) (hq : Regular Q x) :
    ∀ᶠ s in 𝓝 (0 : Change), (metricValue M P Q x s).IsInvertible ∧
      0 < determinant M P Q x s := by
  have hm := (smooth_metricValue h.toRegular hp hq).continuousAt
  have hd := (smooth_determinant h.toRegular hp hq).continuousAt
  have hi : (metricValue M P Q x 0).IsInvertible := by simpa using h.invertible
  have hg : 0 < determinant M P Q x 0 := by rw [h.determinant_zero]; norm_num
  exact (hm.eventually hi.eventually_nhds).and (hd.eventually (lt_mem_nhds hg))

def metricNormal (M P Q : Tensor) (x z : Param) (r : ℝ) : Space :=
  project (metricValue M P Q x (0,r)) (hor eU) (hor eV) (ver z)

/-- The lowered, normal component of the acceleration of the fixed torus. -/
def metricShape (M P Q : Tensor) (x i j z : Param) (r : ℝ) :=
  acceleration M P Q x i j (0,r) (metricNormal M P Q x z r)

theorem projected_metric (h : Adapted M x) (hp : Regular P x) (hq : Regular Q x)
    (i j z : Param) :
    HasDerivAt (metricShape M P Q x i j z) (shape P x i j z) 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a, metricValue M P Q x (0,r) (hor a) (metricNormal M P Q x z r) = 0 := by
  let A (r : ℝ) := metricValue M P Q x (0,r)
  have hs : ContDiffAt ℝ ∞ A 0 :=
    (smooth_metricValue h.toRegular hp hq).comp (0 : ℝ)
      (f := fun r ↦ (0,r)) (contDiffAt_const.prodMk contDiffAt_id)
  have hsym (r : ℝ) : sym (A r) := by
    simp only [A, metricValue, polynomial, Function.comp_apply, point_zero]
    exact perturb_sym h.symmetric.self_of_nhds hp.symmetric.self_of_nhds
      hq.symmetric.self_of_nhds r
  obtain ⟨hn,hz,ho⟩ := smooth_project h z hs (u := fun _ ↦ hor eU) (v := fun _ ↦ hor eV)
    contDiffAt_const contDiffAt_const (metricValue_zero M P Q x) rfl rfl
    (.of_forall hsym)
  refine ⟨metric_variation h hp hq i j z (hn.differentiableAt (by simp)) hz, ?_⟩
  filter_upwards [ho] with r hr a
  have he : a = a.1 • eU + a.2 • eV := by ext <;> simp [eU, eV]
  change A r (hor a) _ = 0
  rw [he, map_add, map_smul, map_smul, map_add, map_smul, map_smul, add_apply,
    smul_apply, smul_apply]
  change a.1 • A r (hor eU) _ + a.2 • A r (hor eV) _ = 0
  have hu : A r (hor eU) (metricNormal M P Q x z r) = 0 := hr.1
  have hv : A r (hor eV) (metricNormal M P Q x z r) = 0 := hr.2
  simp only [hu, hv, smul_zero, add_zero]

end Hopf.Ambient.Normal
