import Hopf.SlopeHessian
import Hopf.FrameDimension

/-!
# Four transverse graph directions at a noncollinear base

The velocities of the four graph slopes complement the velocities of flat frames
at the zero-slope frame when the two sphere points are noncollinear.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

/-- The velocity of the three ambient columns when the four graph slopes vary. -/
def slopeVector (m : Vec) : Four →ₗ[ℝ] Columns where
  toFun q := (0, axial m (q.1 + q.2.2.1) (q.2.2.1 - q.1),
    axial m (q.2.1 + q.2.2.2) (q.2.1 - q.2.2.2))
  map_add' u v := by ext <;> simp [axial] <;> ring
  map_smul' r u := by ext <;> simp [axial] <;> ring

/-- A straight ray in slope coordinates realizes its prescribed velocity. -/
theorem graph_speed {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    frameSpeed (fun s : ℝ ↦ graph z hz (s*α) (s*β) (s*γ) (s*δ)) =
      slopeVector z.2 (α, β, γ, δ) := by
  have rate (a : ℝ) : HasDerivAt (fun s : ℝ ↦ s * a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const a
  have d := (((rate α).add (rate γ)).smul_const z.2).prodMk
    (((rate γ).sub (rate α)).smul_const z.2)
  have e := (((rate β).add (rate δ)).smul_const z.2).prodMk
    (((rate β).sub (rate δ)).smul_const z.2)
  apply HasDerivAt.deriv
  exact (hasDerivAt_const (0 : ℝ) z.1).prodMk
    ((d.const_add (torusVector z.1 z.2 (-1) 1)).prodMk
    (e.const_add (torusVector z.1 z.2 1 1)))

attribute [local irreducible] frameSpeed sec

private theorem zero_on_torus {z : Anchor} (hz : z ∈ anchors) :
    OnTorus (graph z hz 0 0 0 0) := by
  apply (background_zero_iff_torus _).mp
  simpa [mul_eq_zero] using (graph_second hz 0 0 0 0).1

private theorem slope_range_le {z : Anchor} (hz : z ∈ anchors) :
    LinearMap.range (slopeVector z.2) ≤ frameSpace (graph z hz 0 0 0 0) := by
  rintro _ ⟨⟨α, β, γ, δ⟩, rfl⟩
  exact mem_frameSpace.mpr ⟨_, graph_curve hz α β γ δ, by simp, graph_speed hz α β γ δ⟩

private theorem eq_zero_of_slope_mem {z : Anchor} (hz : z ∈ anchors)
    (lo : -1 < dot z.1.1 z.1.2) (hi : dot z.1.1 z.1.2 < 1)
    (q : Four) (hq : slopeVector z.2 q ∈ torusSpace (graph z hz 0 0 0 0)) : q = 0 := by
  obtain ⟨α, β, γ, δ⟩ := q
  let y := fun s : ℝ ↦ graph z hz (s*α) (s*β) (s*γ) (s*δ)
  have h₀ : y 0 = graph z hz 0 0 0 0 := by simp [y]
  have ht : OnTorus (y 0) := h₀ ▸ zero_on_torus hz
  have hv : frameSpeed y ∈ torusSpace (y 0) := by
    rw [h₀]
    exact (graph_speed hz α β γ δ).symm ▸ hq
  have hd := (second_zero_iff_mem_torusSpace (graph_curve hz α β γ δ) ht).mpr hv
  have d₂ : iteratedDeriv 2 (fun s ↦ sec 0 0 (y s)) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd
  have hscaled : iteratedDeriv 2 (fun s ↦ 18 * sec 0 0 (y s)) 0 = 0 := by
    rw [iteratedDeriv_const_mul_field 18 (fun s ↦ sec 0 0 (y s)), d₂, mul_zero]
  have hk := (graph_kernel hz α β γ δ).1.mp hscaled
  simp only [ite_eq_right hi.ne, ite_eq_right lo.ne'] at hk
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hk
  rfl

/-- Every velocity at the zero-slope frame of a noncollinear anchor has a unique
four-slope component modulo velocities in the common-axis locus. -/
theorem slope_complement {z : Anchor} (hz : z ∈ anchors)
    (lo : -1 < dot z.1.1 z.1.2) (hi : dot z.1.1 z.1.2 < 1) :
    let x := graph z hz 0 0 0 0
    ∀ w ∈ frameSpace x, ∃! q : Four, w - slopeVector z.2 q ∈ torusSpace x := by
  let x := graph z hz 0 0 0 0
  let L := slopeVector z.2
  have ht : OnTorus x := zero_on_torus hz
  have hker (q : Four) (hq : L q ∈ torusSpace x) : q = 0 := eq_zero_of_slope_mem hz lo hi q hq
  have hinj : Function.Injective L := by
    intro q r h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
    exact (torusSpace x).zero_mem
  have hdis : Disjoint (LinearMap.range L) (torusSpace x) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨q, rfl⟩ hq
    rw [hker q hq, map_zero]
  have hr : Module.finrank ℝ (LinearMap.range L) = 4 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    norm_num [Four, Module.finrank_prod]
  have hsum : LinearMap.range L ⊔ torusSpace x = frameSpace x := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (slope_range_le hz) (torus_codimension_four ht).1)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (torusSpace x)
    rw [hdis.eq_bot, finrank_bot, add_zero, hr, finrank_torusSpace ht] at h
    rw [h, finrank_frameSpace]
  change ∀ w ∈ frameSpace x, ∃! q : Four, w - L q ∈ torusSpace x
  intro w hw
  rw [← hsum] at hw
  obtain ⟨_, ⟨q, rfl⟩, t, ht', he⟩ := Submodule.mem_sup.mp hw
  have hq : w - L q ∈ torusSpace x := by simpa [← he] using ht'
  refine ⟨q, hq, ?_⟩
  intro r hr'
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_left] using (torusSpace x).sub_mem hq hr'

end Hopf.Ambient.Slope
