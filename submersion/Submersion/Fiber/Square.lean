module

public import Submersion.Fiber.Reconstruction
public import Submersion.Smooth

/-!
# Compactly supported data on the unit square

Every ball of positive radius fits into the middle of the square
by affine rescaling. A fixed cutoff is one there and vanishes
near all four sides.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Metric

abbrev Plane := ℝ × ℝ

def center : Plane := (1/2, 1/2)
def cap : ContDiffBump center := ⟨1/4, 3/8, by norm_num, by norm_num⟩
def shrink (r : ℝ) (v : Plane) := center + (4*r)⁻¹ • v
def stretch (r : ℝ) (v : Plane) := (4*r) • (v - center)

theorem smooth_shrink (r : ℝ) : ContDiff ℝ ∞ (shrink r) :=
  contDiff_const.add (contDiff_id.const_smul ((4*r)⁻¹))

theorem smooth_stretch (r : ℝ) : ContDiff ℝ ∞ (stretch r) :=
  (contDiff_id.sub contDiff_const).const_smul (4*r)

theorem stretch_shrink {r : ℝ} (hr : 0 < r) (v : Plane) :
    stretch r (shrink r v) = v := by
  rw [stretch, shrink, add_sub_cancel_left, smul_inv_smul₀ (by positivity : 4*r ≠ 0)]

theorem shrink_mem {r : ℝ} (hr : 0 < r) {v : Plane} (hv : v ∈ ball (0:Plane) r) :
    shrink r v ∈ closedBall center (1/4) := by
  rw [mem_closedBall, dist_eq_norm, shrink, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4*r), inv_mul_le_iff₀ (by positivity : 0 < 4*r)]
  rw [mem_ball, dist_zero_right] at hv
  linarith

theorem central {x : ℝ} (h : dist x (1/2:ℝ) ≤ 1/4) : x ∈ Ioc (0:ℝ) 1 := by
  rw [Real.dist_eq, abs_le] at h
  exact ⟨by linarith, by linarith⟩

theorem inside {r : ℝ} (hr : 0 < r) {v : Plane} (hv : v ∈ ball (0:Plane) r) :
    (shrink r v).1 ∈ Ioc (0:ℝ) 1 ∧ (shrink r v).2 ∈ Ioc (0:ℝ) 1 := by
  have b := mem_closedBall.mp (shrink_mem hr hv)
  rw [Prod.dist_eq, max_le_iff] at b
  exact ⟨central b.1, central b.2⟩

theorem side : ∀ᶠ t : ℝ in 𝓝 0, 3/8 ≤ dist t (1/2:ℝ) ∧ 3/8 ≤ dist (t+1) (1/2:ℝ) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1/8:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1/8)] with t ht
  rw [Real.dist_eq, Real.dist_eq]
  constructor
  · linarith [ht.2, neg_le_abs (t-1/2)]
  · linarith [ht.1, le_abs_self (t+1-1/2)]

variable {E : Type}

theorem square_ends {f : Double E → ℂ}
    (off : ∀ x t u, 3/8 ≤ dist (t,u) center → f ((x,t),u) = 0) :
    Joined f ∧ ∀ n, Joined (analyze n f) := by
  constructor
  · rintro ⟨x,t⟩
    filter_upwards [side] with u hu
    rw [off _ _ _ (hu.2.trans (le_max_right _ _)), off _ _ _ (hu.1.trans (le_max_right _ _))]
  intro n x
  filter_upwards [side] with t ht
  apply coeff_congr
  intro u _
  exact (off x (t+1) u (ht.2.trans (le_max_left _ _))).trans
    (off x t u (ht.1.trans (le_max_left _ _))).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tile (r : ℝ) (f : Smooth (E × Plane)) (z : Double E) : ℂ :=
  (cap (z.1.2,z.2) * f.val (z.1.1,stretch r (z.1.2,z.2)) : ℝ)

theorem tile_square (r : ℝ) (f : Smooth (E × Plane)) : Square (tile r f) := by
  have off (x t u) (h : 3/8 ≤ dist (t,u) center) : tile r f ((x,t),u) = 0 := by
    simp only [tile, cap.zero_of_le_dist h, zero_mul, Complex.ofReal_zero]
  obtain ⟨a,b⟩ := square_ends off
  have s : ContDiff ℝ ∞ (fun z : Double E ↦ (z.1.2,z.2)) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have sf : ContDiff ℝ ∞ f.val := f.2
  exact ⟨Complex.ofRealCLM.contDiff.comp ((cap.contDiff.comp s).mul
    (sf.comp (contDiff_fst.fst.prodMk ((smooth_stretch r).comp s)))), a,b⟩

theorem on_tile {r : ℝ} (hr : 0 < r) (f : Smooth (E × Plane)) (x : E)
    {v : Plane} (hv : v ∈ ball (0:Plane) r) :
    tile r f ((x,(shrink r v).1),(shrink r v).2) = f.val (x,v) := by
  have hit : cap (shrink r v) = 1 := cap.one_of_mem_closedBall (shrink_mem hr hv)
  simp only [tile, Prod.mk.eta, hit, one_mul, stretch_shrink hr]

end Submersion.Fiber
