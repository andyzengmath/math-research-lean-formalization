import Hopf.HeightSpace
import Hopf.Equator

/-!
# Tilting the common equatorial axis

Simultaneously rotating the two base points and their common axis gives curves of
great-circle tori. Projecting the moving frame to its heights computes both tilt velocities.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger
open scoped ContDiff

/-- Heights of the equatorial frame velocity for a rotation in the xz-plane. -/
def tiltA (p : E) : E := ((p.1.1, -p.1.2.1, 0), (p.2.1, 0, -p.2.2.1))

/-- Heights of the equatorial frame velocity for a rotation in the yz-plane. -/
def tiltB (p : E) : E := ((p.1.2.1, p.1.1, 0), (p.2.2.1, 0, p.2.1))

private def turn (b : Bool) (s : ℝ) (u : Vec) : Vec :=
  if b then
    (u.1, Real.cos s * u.2.1 - Real.sin s * u.2.2, Real.sin s * u.2.1 + Real.cos s * u.2.2)
  else
    (Real.cos s * u.1 - Real.sin s * u.2.2, u.2.1, Real.sin s * u.1 + Real.cos s * u.2.2)

private theorem turn_dot (b : Bool) (s : ℝ) (u v : Vec) :
    dot (turn b s u) (turn b s v) = dot u v := by
  cases b <;> simp [turn, dot]
  · linear_combination (u.1 * v.1 + u.2.2 * v.2.2) * Real.sin_sq_add_cos_sq s
  · linear_combination (u.2.1 * v.2.1 + u.2.2 * v.2.2) * Real.sin_sq_add_cos_sq s

private theorem turn_zero (b : Bool) (u : Vec) : turn b 0 u = u := by
  cases b <;> simp [turn]

private def movingFrame (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (s : ℝ) : Frame ℝ :=
  torusFrame (turn b s p.1, turn b s p.2) (turn b s eC)
    ⟨(turn_dot ..).trans hp.1, (turn_dot ..).trans hp.2⟩
    ((turn_dot ..).trans (by norm_num [dot, eC]))
    ((turn_dot ..).trans hs) ((turn_dot ..).trans ht)

private theorem moving_zero (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    movingFrame b p hp hs ht 0 = equatorFrame p hp hs ht := by
  apply Frame.ext <;> simp [movingFrame, equatorFrame, torusFrame, turn_zero]

private theorem moving_flat (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (s : ℝ) : OnTorus (movingFrame b p hp hs ht s) := by
  let m := turn b s eC
  refine ⟨m, (turn_dot ..).trans (by norm_num [dot, eC]),
    ⟨(turn_dot ..).trans hs, (turn_dot ..).trans ht⟩, ?_, ?_⟩ <;>
    constructor <;> dsimp [movingFrame, torusFrame, torusU, torusV, m, dot, cross, zero3] <;> ring

private theorem moving_smooth (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) : FrameCurve (movingFrame b p hp hs ht) := by
  have smooth (u : Vec) : ContDiffAt ℝ ∞ (fun s ↦ turn b s u) 0 := by
    cases b <;> simp only [turn, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  exact ⟨(smooth p.1).prodMk (smooth p.2),
    (smooth_cross (smooth eC) (smooth p.1)).prodMk contDiffAt_const,
    contDiffAt_const.prodMk (smooth_cross (smooth eC) (smooth p.2))⟩

private theorem moving_heights (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (s : ℝ) :
    heights (columns (movingFrame b p hp hs ht s)) =
      Real.sin s • (if b then tiltB p else tiltA p) := by
  have hx : p.1.2.2 = 0 := by simpa [zs, dot, eC] using hs
  have hy : p.2.2.2 = 0 := by simpa [zt, dot, eC] using ht
  cases b <;> ext <;>
    simp [heights, columns, movingFrame, torusFrame, torusU, torusV, turn, tiltA, tiltB,
      zs, zt, dot, cross, eC, zero3, hx, hy]

private theorem tilt_realized (b : Bool) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    ∃ w ∈ torusSpace (equatorFrame p hp hs ht), heights w = if b then tiltB p else tiltA p := by
  let y := movingFrame b p hp hs ht
  let v := if b then tiltB p else tiltA p
  have hy : FrameCurve y := moving_smooth b p hp hs ht
  have h₀ : y 0 = equatorFrame p hp hs ht := moving_zero b p hp hs ht
  have flat : ∀ s, OnTorus (y s) := moving_flat b p hp hs ht
  refine ⟨frameSpeed y, (mem_torusSpace (h₀ ▸ flat 0) _).mpr ⟨y, hy, h₀, rfl, flat⟩, ?_⟩
  have dy := ((columns_smooth_iff y).mpr hy).differentiableAt (by simp)
  have dh := heights.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 dy.hasDerivAt
  change HasDerivAt (fun s ↦ heights (columns (y s))) (heights (frameSpeed y)) 0 at dh
  have eqn : (fun s ↦ heights (columns (y s))) = fun s ↦ Real.sin s • v :=
    funext (moving_heights b p hp hs ht)
  rw [eqn] at dh
  exact dh.unique (by simpa using (Real.hasDerivAt_sin 0).smul_const v)

/-- The first coordinate tilt is realized by a curve of flat frames. -/
theorem tiltA_realized (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    ∃ w ∈ torusSpace (equatorFrame p hp hs ht), heights w = tiltA p :=
  tilt_realized false p hp hs ht

/-- The second coordinate tilt is realized by a curve of flat frames. -/
theorem tiltB_realized (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    ∃ w ∈ torusSpace (equatorFrame p hp hs ht), heights w = tiltB p :=
  tilt_realized true p hp hs ht

end Hopf.Ambient.Deformation
