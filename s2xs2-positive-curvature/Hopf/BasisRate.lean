import Hopf.HeightSpace
import Hopf.FrameRealization
import Hopf.AreaScreen

/-!
# Changes of basis of an ordered frame

Four scalar coefficients vary the two generators inside their common plane. The resulting
velocities are realized by frame germs along which every sectional curvature is constant.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger Filter
open scoped Topology ContDiff

/-- The velocity of the ordered frame under an infinitesimal two-by-two change of basis. -/
def basisRate (z : Frame ℝ) : Four →ₗ[ℝ] Columns where
  toFun a := (0, a.1 • z.u + a.2.1 • z.v, a.2.2.1 • z.u + a.2.2.2 • z.v)
  map_add' a b := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;>
      simp [add_smul, add_assoc, add_left_comm]
  map_smul' c a := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp [smul_add, smul_smul]

theorem basisRate_injective (z : Frame ℝ) : Function.Injective (basisRate z) := by
  apply (injective_iff_map_eq_zero (basisRate z)).mpr
  intro a ha
  obtain ⟨h₁, h₂⟩ := z.independent a.1 a.2.1 (congrArg (fun w : Columns ↦ w.2.1) ha)
  obtain ⟨h₃, h₄⟩ := z.independent a.2.2.1 a.2.2.2 (congrArg (fun w : Columns ↦ w.2.2) ha)
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

private theorem tangent_combination {p u v : E} (hu : tangentAt p u) (hv : tangentAt p v)
    (c d : ℝ) : tangentAt p (c • u + d • v) := by
  change tangentAt p (add6 (scale6 c u) (scale6 d v))
  simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, hu.1, hu.2, hv.1, hv.2]

/-- Every basis velocity is realized by a locally affine curve preserving sectional curvature. -/
theorem basisRate_curve (z : Frame ℝ) (a : Four) :
    ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = basisRate z a ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), columns (x s) = columns z + s • basisRate z a) ∧
      ∀ t r : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), sec t r (x s) = sec t r z := by
  classical
  let y (s : ℝ) : Columns :=
    (z.p, (1 + s * a.1) • z.u + (s * a.2.1) • z.v,
      (s * a.2.2.1) • z.u + (1 + s * a.2.2.2) • z.v)
  have line : y = fun s ↦ columns z + s • basisRate z a := by
    funext s
    refine Prod.ext (by simp [y, columns, basisRate]) (Prod.ext ?_ ?_) <;>
      simp [y, columns, basisRate, add_smul, smul_add, smul_smul, add_assoc, add_comm,
        add_left_comm]
  have hy : ContDiffAt ℝ ∞ y 0 := by
    rw [line]
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h₀ : y 0 = columns z := by simp [line]
  let x (s : ℝ) : Frame ℝ :=
    if h : Independent (y s).2.1 (y s).2.2 then
      ⟨z.p, (y s).2.1, (y s).2.2, z.hp, tangent_combination z.hu z.hv _ _,
        tangent_combination z.hu z.hv _ _, h⟩
    else z
  have he : (fun s ↦ columns (x s)) =ᶠ[𝓝 (0 : ℝ)] y := by
    filter_upwards [independent_near_columns hy h₀] with s h
    dsimp only [x]
    rw [dite_eq_left h]
    rfl
  have hz := he.eq_of_nhds.trans h₀
  have dy : HasDerivAt y (basisRate z a) 0 := by
    rw [line]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisRate z a)).const_add (columns z)
  refine ⟨x, (columns_smooth_iff x).mp (hy.congr_of_eventuallyEq he),
    Frame.ext (congrArg Prod.fst hz) (congrArg (fun w ↦ w.2.1) hz) (congrArg (fun w ↦ w.2.2) hz),
    (dy.congr_of_eventuallyEq he).deriv, ?_, ?_⟩
  · filter_upwards [he] with s hs using hs.trans (congrFun line s)
  let D (s : ℝ) := (1 + s * a.1) * (1 + s * a.2.2.2) - (s * a.2.1) * (s * a.2.2.1)
  have hD : ContinuousAt D 0 := by dsimp [D]; fun_prop
  intro t r
  filter_upwards [he, hD.eventually_ne (show D 0 ≠ 0 by simp [D])] with s hs hd
  change sectionValue t r (columns (x s)).1 (columns (x s)).2.1 (columns (x s)).2.2 = _
  rw [hs]
  exact sectionValue_basis t r z.hp z.u z.v _ _ _ _ hd

theorem basisRate_mem (z : Frame ℝ) (a : Four) : basisRate z a ∈ frameSpace z := by
  obtain ⟨x, hx, h₀, hv, _, _⟩ := basisRate_curve z a
  exact mem_frameSpace.mpr ⟨x, hx, h₀, hv⟩

theorem heights_basisRate {z : Frame ℝ} (hz : heightSq (columns z) = 0) (a : Four) :
    heights (basisRate z a) = 0 := by
  obtain ⟨_, hu, hv⟩ := (heightSq_zero _).mp hz
  apply (heights_zero _).mpr
  apply (heightSq_zero _).mpr
  refine ⟨?_, tangent_combination (p := (eC, eC)) hu hv _ _,
    tangent_combination (p := (eC, eC)) hu hv _ _⟩
  change aligned eC (0 : E)
  simp [aligned, dot]

end Hopf.Ambient.Deformation
