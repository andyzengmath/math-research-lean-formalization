import Hopf.FrameGerm

/-!
# The Hessian kills each equatorial displacement

Reflection preserves the correction to an actual frame. A fixed
displacement therefore stays in the zero set, and the full differential
of the curvature is zero along it. Differentiating that differential
gives vanishing against any second argument.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sectionGerm sectionHessian displace heightSq sec fixedFactor

theorem equatorial_zero {t : ℝ} {z : Frame ℝ} (ht : Admissible t 0)
    (hz : heightSq (columns z) = 0) : sec t 0 z = 0 := by
  obtain ⟨p,u,v⟩ := (heightSq_zero _).mp hz
  have h : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
  have e : tiltSq (z.p,eC) = 0 := by simp [tiltSq, dot, eA, eB, eC]
  have eq := torus_factor (x := z) t h p u v
  rw [(fixedFactor_equator (z := (z.p,eC)) ht ⟨z.hp,h,p⟩ e).1, mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

theorem fixed_columns {w : Columns} : reflectColumns w = w ↔ heightSq w = 0 :=
  reflectColumns_fixed.trans (heightSq_zero _).symm

theorem fixed_displacement {z : Frame ℝ} {w : Columns}
    (hz : heightSq (columns z) = 0) (hw : heightSq w = 0) :
    heightSq (displace (columns z) w) = 0 := by
  rw [← fixed_columns, ← reflect_displace, fixed_columns.mpr hz, fixed_columns.mpr hw]

theorem fixed_gradient {t : ℝ} (ht : Admissible t 0) (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x)
    {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    ∀ᶠ w in 𝓝 (0 : Columns), heightSq w = 0 → fderiv ℝ (sectionGerm t z) w = 0 := by
  have h : ContinuousAt (fun w : Columns ↦ (columns z,w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have ok : ∀ᶠ w in 𝓝 (0 : Columns), usable (columns z) w := h.eventually (usable_near z)
  filter_upwards [eventually_eventually_nhds.mpr ok] with w hnear
  intro hw
  obtain ⟨x, ex⟩ := displace_frame (q := columns z) z.hp hnear.self_of_nhds
  have zero : sectionGerm t z w = 0 := by
    rw [germ_value ex t]
    apply equatorial_zero ht
    rw [← ex]
    exact fixed_displacement hz hw
  have m : IsLocalMin (sectionGerm t z) w := by
    filter_upwards [hnear] with u hu
    obtain ⟨y, ey⟩ := displace_frame (q := columns z) z.hp hu
    rw [zero, germ_value ey t]
    exact hn y
  exact m.fderiv_eq_zero

theorem equator_critical {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    fderiv ℝ (sectionGerm t z) 0 = 0 :=
  (fixed_gradient ht hn hz).self_of_nhds (by simp [heightSq, verticalSq, zs, zt, dot])

theorem hessian_fixed {t : ℝ} (ht : Admissible t 0)
    (hn : ∀ x : Frame ℝ, 0 ≤ sec t 0 x) {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    {w : Columns} (hw : heightSq w = 0) : sectionHessian t z w = 0 := by
  have line : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have c : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using line.continuousAt.tendsto
  let G := fderiv ℝ (sectionGerm t z)
  have h : (G ∘ fun s : ℝ ↦ s • w) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [c.eventually (fixed_gradient ht hn hz)] with s hs
    exact hs (fixed_columns.mp (by rw [map_smul, fixed_columns.mpr hw]))
  have d : DifferentiableAt ℝ G 0 :=
    ((germ_smooth ht z).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have k := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  rw [sectionHessian]
  exact k.unique ((hasDerivAt_const (0 : ℝ) (0 : Columns →L[ℝ] ℝ)).congr_of_eventuallyEq h)

end Hopf.Ambient.Deformation
