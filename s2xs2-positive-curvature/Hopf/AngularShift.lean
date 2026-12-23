import Hopf.TorusChart
import Hopf.TorusFamily
import Hopf.StereographicJet
import Hopf.LiftMetric

/-!
# Angular velocities and transverse accelerations in the centered chart

The two sphere coordinates depend on separate angular parameters. This gives
the transverse and mixed second derivatives of the projected chart at points
on either coordinate axis of an arbitrary common great-circle torus.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Deformation
open Cheeger

private theorem angular_position {p : E} {m : V3 ℝ} (hz : (p, m) ∈ anchors) (a b : ℝ) :
    position p (a • torusU p m + b • torusV p m) =
      (chart3 p.1 (a • cross m p.1), chart3 p.2 (b • cross m p.2)) := by
  obtain ⟨hp, hm, hx, hy⟩ := hz
  let frame := torusFrame p m hp hm hx hy
  have hu : tangentAt p (torusU p m) := frame.hu
  have hv : tangentAt p (torusV p m) := frame.hv
  simp only [position, map_add, map_smul, proj_eq hu, proj_eq hv]
  simp [chart, torusU, torusV, show (zero3 : V3 ℝ) = 0 from rfl]

/-- An angular shift preserves the common axis and scales the two angular chart velocities. -/
theorem angular_shift {z : Anchor} (hz : z ∈ anchors) (a b : ℝ) :
    let u := torusU z.1 z.2
    let v := torusV z.1 z.2
    let w := a • u + b • v
    let y := position z.1 w
    (y, z.2) ∈ anchors ∧
      velocity z.1 w u = speed a • torusU y z.2 ∧
      velocity z.1 w v = speed b • torusV y z.2 := by
  rcases z with ⟨p, m⟩
  have coords := angular_position hz a b
  obtain ⟨hp, hm, hx, hy⟩ := hz
  let frame := torusFrame p m hp hm hx hy
  have hu : tangentAt p (torusU p m) := frame.hu
  have hv : tangentAt p (torusV p m) := frame.hv
  have perp (x : V3 ℝ) (h : dot m x = 0) (k : ℝ) :
      dot m (chart3 x (k • cross m x)) = 0 := by
    have hc : dot m (cross m x) = 0 := by dsimp [dot, cross]; ring
    have scale (c : ℝ) (q : V3 ℝ) : dot m (c • q) = c * dot m q := dot_scale_right c m q
    have add (q r : V3 ℝ) : dot m (q + r) = dot m q + dot m r := dot_add_right m q r
    simp [chart3, scale, add, h, hc]
  dsimp only
  constructor
  · refine ⟨chart_unit p _ hp (proj_tangent hp _), hm, ?_, ?_⟩
    · rw [coords]
      exact perp p.1 hx a
    · rw [coords]
      exact perp p.2 hy b
  · simpa only [velocity, ContinuousLinearMap.comp_apply, position, map_add, map_smul,
      proj_eq hu, proj_eq hv] using torus_derivatives p m hp hm hx hy a b

private theorem velocity_line (p w i j : E) :
    HasDerivAt (fun t : ℝ ↦ velocity p (w + t • i) j) (fderiv ℝ (velocity p) w i j) 0 := by
  have smooth : ContDiffAt ℝ ∞ (velocity p) w :=
    smooth_operator (smooth_velocity contDiffAt_const contDiffAt_fst contDiffAt_snd)
  have line : HasDerivAt (fun t : ℝ ↦ w + t • i) i 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const i).const_add w
  have h := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  simpa only [Function.comp_def, map_zero, add_zero] using h.clm_apply (hasDerivAt_const (0 : ℝ) j)

/-- Along either angular axis the transverse acceleration is centered and the mixed one vanishes. -/
theorem shifted_acceleration {z : Anchor} (hz : z ∈ anchors) (s : ℝ) :
    let p := z.1
    let u := torusU p z.2
    let v := torusV p z.2
    let A := fderiv ℝ (velocity p) (s • u)
    let B := fderiv ℝ (velocity p) (s • v)
    A v v = acceleration (position p (s • u)) v v ∧
      B u u = acceleration (position p (s • v)) u u ∧
      A u v = 0 ∧ B u v = 0 := by
  rcases z with ⟨p, m⟩
  let u := torusU p m
  let v := torusV p m
  let frame := torusFrame p m hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have hu : tangentAt p u := frame.hu
  have hv : tangentAt p v := frame.hv
  have coords (a b : ℝ) : position p (a • u + b • v) =
      (chart3 p.1 (a • cross m p.1), chart3 p.2 (b • cross m p.2)) :=
    angular_position hz a b
  have first (a b : ℝ) : velocity p (a • u + b • v) u = velocity p (a • u) u := by
    calc
      _ = speed a • torusU (position p (a • u + b • v)) m := (angular_shift hz a b).2.1
      _ = speed a • torusU (position p (a • u + (0 : ℝ) • v)) m := by
        rw [coords a b, coords a 0]
        rfl
      _ = _ := by simpa [u, v] using (angular_shift hz a 0).2.1.symm
  have second (a b : ℝ) : velocity p (a • u + b • v) v = velocity p (b • v) v := by
    calc
      _ = speed b • torusV (position p (a • u + b • v)) m := (angular_shift hz a b).2.2
      _ = speed b • torusV (position p ((0 : ℝ) • u + b • v)) m := by
        rw [coords a b, coords 0 b]
        rfl
      _ = _ := by simpa [u, v] using (angular_shift hz 0 b).2.2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := velocity_line p (s • u) v v
    simp_rw [second] at h
    have pos := coords s 0
    simp only [zero_smul, add_zero] at pos
    change fderiv ℝ (velocity p) (s • u) v v = acceleration (position p (s • u)) v v
    rw [h.unique (velocity_derivative p v v), proj_eq hv, pos]
    simp [acceleration, v, torusV, chart3, dot, zero3]
  · have h := velocity_line p (s • v) u u
    have e (t : ℝ) : velocity p (s • v + t • u) u = velocity p (t • u) u := by
      rw [add_comm, first]
    simp_rw [e] at h
    have pos := coords 0 s
    simp only [zero_smul, zero_add] at pos
    change fderiv ℝ (velocity p) (s • v) u u = acceleration (position p (s • v)) u u
    rw [h.unique (velocity_derivative p u u), proj_eq hu, pos]
    simp [acceleration, u, torusU, chart3, dot, zero3]
  · have h := velocity_line p (s • u) u v
    have e (a : ℝ) : velocity p (a • u) v = velocity p 0 v := by simpa using second a 0
    simp_rw [← add_smul, e] at h
    exact h.unique (hasDerivAt_const 0 _)
  · have h := velocity_line p (s • v) u v
    have e (t : ℝ) : velocity p (s • v + t • u) v = velocity p (s • v) v := by
      rw [add_comm, second]
    simp_rw [e] at h
    exact h.unique (hasDerivAt_const 0 _)

end Hopf.Ambient.Deformation
