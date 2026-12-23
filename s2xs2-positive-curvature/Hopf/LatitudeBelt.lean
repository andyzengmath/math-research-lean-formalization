import Hopf.LatitudeRegion
import Hopf.LatitudeCalculus

/-!
# Signed latitudes and the support of the perturbation
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space)

/-- Read off the two signed latitudes from the heights in the product of spheres. -/
def lat (p : E) : Param := (Real.arcsin p.1.2.2, Real.arcsin p.2.2.2)

def latitudeSq (p : E) : ℝ := (lat p).1 ^ 2 + (lat p).2 ^ 2

theorem lat_chart {y : Space} (hy : inside y.2) : lat (chart y) = y.2 :=
  Prod.ext (Real.arcsin_sin' (Set.Ioo_subset_Icc_self (abs_lt.mp hy.1)))
    (Real.arcsin_sin' (Set.Ioo_subset_Icc_self (abs_lt.mp hy.2)))

theorem continuous_lat : Continuous lat := by
  exact (Real.continuous_arcsin.comp continuous_fst.snd.snd).prodMk
    (Real.continuous_arcsin.comp continuous_snd.snd.snd)

theorem continuous_latitudeSq : Continuous latitudeSq :=
  (continuous_lat.fst.pow 2).add (continuous_lat.snd.pow 2)

private theorem vertical_bound {u : V3 ℝ} (hu : dot u u = 1) (hr : 0 < radiusSq u) :
    u.2.2 ≠ -1 ∧ u.2.2 ≠ 1 := by
  simp only [dot] at hu
  unfold radiusSq at hr
  constructor <;> intro he <;> rw [he] at hu <;> linarith

theorem smooth_lat {p : E} (hp : unitSphereProduct p) (hv : visible p) :
    ContDiffAt ℝ ∞ lat p := by
  obtain ⟨h₁,h₂⟩ := vertical_bound hp.1 hv.1
  obtain ⟨h₃,h₄⟩ := vertical_bound hp.2 hv.2
  exact ((Real.contDiffAt_arcsin h₁ h₂).comp p contDiffAt_fst.snd.snd).prodMk
    ((Real.contDiffAt_arcsin h₃ h₄).comp p contDiffAt_snd.snd.snd)

private theorem polar_height {u : V3 ℝ} (hu : dot u u = 1) (hr : ¬ 0 < radiusSq u) :
    (Real.pi / 2) ^ 2 = Real.arcsin u.2.2 ^ 2 := by
  simp only [dot] at hu
  have hn : radiusSq u = 0 := le_antisymm (not_lt.mp hr) (by unfold radiusSq; positivity)
  unfold radiusSq at hn
  have h : (u.2.2 - 1) * (u.2.2 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, Real.arcsin_one]
  · rw [eq_neg_of_add_eq_zero_left h, Real.arcsin_neg_one, neg_sq]

/-- A cap about either pole misses the prescribed tube. -/
theorem outside_cap {δ : ℝ} (hd : 0 < δ) (hb : δ < Real.pi / 2)
    {p : E} (hp : unitSphereProduct p) (hv : ¬ visible p) :
    ∀ᶠ q in 𝓝 p, δ^2 ≤ latitudeSq q := by
  have lo : (Real.pi / 2)^2 ≤ latitudeSq p := by
    by_cases h : 0 < radiusSq p.1
    · rw [polar_height hp.2 (fun hh ↦ hv ⟨h,hh⟩)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [polar_height hp.1 h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hi : δ^2 < latitudeSq p := lt_of_lt_of_le (sq_lt_sq' (by linarith) hb) lo
  exact (continuous_latitudeSq.continuousAt.eventually (lt_mem_nhds hi)).mono fun _ he ↦ he.le

end Hopf.Ambient.Latitude
