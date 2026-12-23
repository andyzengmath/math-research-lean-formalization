import Hopf.FrameDifferentials
import Hopf.Parity

/-!
# The response differential on an equatorial frame

At a fixed frame the response is invariant under simultaneous reflection.
Along a displacement fixed by reflection both sectional curvatures vanish.
These two identities determine the full differential.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

def reflectColumns : Columns →L[ℝ] Columns := mirror.prodMap (mirror.prodMap mirror)

theorem reflectColumns_fixed {q : Columns} :
    reflectColumns q = q ↔ aligned eC q.1 ∧ aligned eC q.2.1 ∧ aligned eC q.2.2 := by
  change (mirror q.1, mirror q.2.1, mirror q.2.2) = (q.1, q.2.1, q.2.2) ↔ _
  simp only [Prod.mk.injEq, mirror_fixed_iff]
  rfl

theorem reflectColumns_twice (q : Columns) : reflectColumns (reflectColumns q) = q :=
  Prod.ext (mirror_involutive q.1)
    (Prod.ext (mirror_involutive q.2.1) (mirror_involutive q.2.2))

theorem reflect_displace (q w : Columns) :
    displace (reflectColumns q) (reflectColumns w) = reflectColumns (displace q w) := by
  have h (u : Columns) :
      reflectColumns u = (mirror u.1, mirror u.2.1, mirror u.2.2) := rfl
  simp only [displace, h, ← map_add, roundtrip_mirror, proj_mirror]

attribute [local irreducible] frameResponse frameBackground responseDiff sectionValue sec
  fixedFactor displace

private theorem displace_reflected_sec {q w : Columns} {x : Frame ℝ}
    (he : displace q w = columns x) (hq : reflectColumns q = q)
    {t : ℝ} (ht : Admissible t 0) :
    ∃ y : Frame ℝ, displace q (reflectColumns w) = columns y ∧
      sec t 0 y = sec t 0 x ∧ sec 0 0 y = sec 0 0 x := by
  have hs : displace q (reflectColumns w) = reflectColumns (columns x) := by
    rw [← he, ← reflect_displace, hq]
  have hu : Independent (mirror x.u) (mirror x.v) := by
    intro a b h
    change a • mirror x.u + b • mirror x.v = 0 at h
    apply x.independent
    change a • x.u + b • x.v = 0
    apply mirror_involutive.injective
    simpa only [map_add, map_smul, map_zero] using h
  have tangent {v : E} (hv : tangentAt x.p v) : tangentAt (mirror x.p) (mirror v) := by
    simpa only [proj_mirror, proj_eq hv] using
      proj_tangent (unitSphereProduct_mirror _ x.hp) (mirror v)
  have h (s : ℝ) (ha : Admissible s 0) :
      sectionValue s 0 (mirror x.p) (mirror x.u) (mirror x.v) =
        sectionValue s 0 x.p x.u x.v := by
    simpa only [neg_zero] using sectionValue_mirror (t := s) (r := 0)
      (by simpa only [neg_zero] using ha) x.p x.hp x.u x.v
  refine ⟨⟨_,_,_,unitSphereProduct_mirror _ x.hp, tangent x.hu, tangent x.hv, hu⟩, hs, ?_, ?_⟩
  · rw [sec, sec]
    exact h t ht
  · rw [sec, sec]
    exact h 0 admissible_zero

private theorem response_invariant {x : Frame ℝ} (hx : reflectColumns (columns x) = columns x)
    {t : ℝ} (ht : Admissible t 0) (hn : t ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : Columns),
      frameResponse t (columns x) (reflectColumns w) = frameResponse t (columns x) w ∧
      (reflectColumns w = w → frameResponse t (columns x) w = 0) := by
  have c : ContinuousAt (fun w : Columns ↦ (columns x,w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (usable_near x)] with w hw
  obtain ⟨y, hy⟩ := displace_frame (q := columns x) x.hp hw
  obtain ⟨z, hz, et, eb⟩ := displace_reflected_sec hy hx ht
  have h (a : Frame ℝ) (v : Columns) (he : displace (columns x) v = columns a) :
      18 * sec t 0 a = 18 * sec 0 0 a + t^2 * frameResponse t (columns x) v := by
    rw [displace_time he ht, frameBackground_at he]
  have a := h y w hy
  have b := h z _ hz
  rw [et, eb, a] at b
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hn) (add_left_cancel b.symm), fun e ↦ ?_⟩
  have k : reflectColumns (columns y) = columns y := by
    rw [← hy, ← reflect_displace, hx, e]
  obtain ⟨p, u, v⟩ := reflectColumns_fixed.mp k
  have hc : dot (eC : Vec) eC = 1 := by norm_num [dot, eC]
  have d := (background_zero_iff_torus y).mpr ⟨eC,hc,p,u,v⟩
  have f := torus_factor (x := y) t hc p u v
  have zero : tiltSq (y.p,eC) = 0 := by simp [tiltSq, dot, eA, eB, eC]
  rw [(fixedFactor_equator (z := (y.p,eC)) ht ⟨y.hp,hc,p⟩ zero).1, mul_zero] at f
  rw [d, mul_zero, zero_add, f] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (pow_ne_zero 2 hn)

private theorem invariant_derivative {f : Columns → ℝ} (df : DifferentiableAt ℝ f 0)
    (he : ∀ᶠ w in 𝓝 (0 : Columns), f (reflectColumns w) = f w ∧
      (reflectColumns w = w → f w = 0)) :
    fderiv ℝ f 0 = 0 := by
  have line (b : Columns) : HasDerivAt (fun s : ℝ ↦ s • b) b 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const b
  have d (b : Columns) :
      HasDerivAt (fun s : ℝ ↦ f (s • b)) (fderiv ℝ f 0 b) 0 :=
    df.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line b) (by simp)
  have ev (b : Columns) : ∀ᶠ s : ℝ in 𝓝 0,
      f (reflectColumns (s • b)) = f (s • b) ∧
        (reflectColumns (s • b) = s • b → f (s • b) = 0) := by
    have h : Tendsto (fun s : ℝ ↦ s • b) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (line b).continuousAt.tendsto
    exact h.eventually he
  apply ContinuousLinearMap.ext
  intro b
  have eq : (fun s : ℝ ↦ f (s • reflectColumns b)) =ᶠ[𝓝 0] fun s ↦ f (s • b) := by
    filter_upwards [ev b] with s e
    rw [← map_smul]
    exact e.1
  have i := (d (reflectColumns b)).unique ((d b).congr_of_eventuallyEq eq)
  let v := b + reflectColumns b
  have j : reflectColumns v = v := by
    unfold v
    rw [map_add, reflectColumns_twice, add_comm]
  have g : (fun s : ℝ ↦ f (s • v)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ev v] with s e
    exact e.2 (by rw [map_smul, j])
  have k := (d v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq g)
  simp only [v, map_add, i] at k
  rw [zero_apply]
  linarith only [k]

theorem responseDiff_fixed {x : Frame ℝ} (hx : reflectColumns (columns x) = columns x)
    {t : ℝ} (ht : Admissible t 0) : responseDiff t (columns x) 0 = 0 := by
  have nonzero (s : ℝ) (ha : Admissible s 0) (hn : s ≠ 0) :
      responseDiff s (columns x) 0 = 0 := by
    have hs : ContDiffAt ℝ ∞ (frameResponse s (columns x)) 0 :=
      smooth_frameResponse contDiffAt_const contDiffAt_const contDiffAt_id ha x.hp
        (center_usable x)
    rw [responseDiff]
    exact invariant_derivative (hs.differentiableAt (by simp)) (response_invariant hx ha hn)
  by_cases hn : t = 0
  · subst t
    have hs : ContinuousAt (fun s : ℝ ↦ responseDiff s (columns x) 0) 0 :=
      (smooth_responseDiff contDiffAt_id contDiffAt_const contDiffAt_const
        admissible_zero x.hp (center_usable x)).continuousAt
    obtain ⟨d, hd, box⟩ := admissible_box
    apply tendsto_nhds_unique_of_eventuallyEq
      (hs.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hd)] with s h ne
    exact nonzero s (box s 0 (by simpa using ne) (by rwa [abs_zero])) h
  exact nonzero t ht hn

end Hopf.Ambient.Deformation
