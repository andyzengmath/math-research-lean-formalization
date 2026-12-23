import Hopf.FlagCoordinates
import Hopf.FrameCurve

/-!
# Frame derivatives and angular coordinates

Equality of the velocities of the three actual frame columns is equivalent
to equality in the coordinates consisting of the base and four angular momenta.
Only equality of the initial frames is required.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

abbrev Columns := E × E × E

def columns (x : Frame ℝ) : Columns := (x.p, x.u, x.v)

def angularColumns (x : Frame ℝ) : Columns := (x.p, flags x.p x.u, flags x.p x.v)

def frameSpeed (x : ℝ → Frame ℝ) : Columns := deriv (fun s ↦ columns (x s)) 0

def flagSpeed (x : ℝ → Frame ℝ) : Columns := deriv (fun s ↦ angularColumns (x s)) 0

def areaSpeed (x : ℝ → Frame ℝ) : Total := deriv (fun s ↦ areaTriple (x s)) 0

theorem columns_smooth_iff (x : ℝ → Frame ℝ) :
    ContDiffAt ℝ ∞ (fun s ↦ columns (x s)) 0 ↔ FrameCurve x :=
  ⟨fun h ↦ ⟨h.fst, h.snd.fst, h.snd.snd⟩, fun h ↦ h.1.prodMk (h.2.1.prodMk h.2.2)⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {p u : X → E}

theorem flags_smooth (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x)
    (hd : denominator (p x) ≠ 0) : ContDiffAt ℝ ∞ (fun s ↦ flags (p s) (u s)) x := by
  have h := smooth_solve3 hp
    (smooth_add3 (smooth_cross hp.fst hu.fst) (smooth_cross hp.snd hu.snd)) hd
  have k := hu.sub (smooth_orbit hp h)
  exact (smooth_cross hp.fst k.fst).prodMk (smooth_cross hp.snd k.snd)

theorem projectFlags_smooth (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun s ↦ projectFlags (p s) (u s)) x := by
  have h := (smooth_cross hu.fst hp.fst).prodMk (smooth_cross hu.snd hp.snd)
  have a := smooth_add3 (smooth_cross hp.fst h.fst) (smooth_cross hp.snd h.snd)
  have c : ContDiffAt ℝ ∞ (fun _ : X ↦ (1/2 : ℝ)) x := contDiffAt_const
  exact h.add (smooth_orbit hp (c.smul a))

end

theorem angularColumns_smooth {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ContDiffAt ℝ ∞ (fun s ↦ angularColumns (x s)) 0 := by
  have hd := (denominator_pos _ (x 0).hp).ne'
  exact hx.1.prodMk ((flags_smooth hx.1 hx.2.1 hd).prodMk (flags_smooth hx.1 hx.2.2 hd))

def encode (z : Columns) : Columns := (z.1, flags z.1 z.2.1, flags z.1 z.2.2)

def decode (z : Columns) : Columns := (z.1, projectFlags z.1 z.2.1, projectFlags z.1 z.2.2)

theorem decode_flags (x : Frame ℝ) : decode (angularColumns x) = columns x := by
  simp only [angularColumns, decode, columns, project_flags x.hp x.hu, project_flags x.hp x.hv]

theorem decode_smooth (z : Columns) : ContDiffAt ℝ ∞ decode z :=
  contDiffAt_fst.prodMk ((projectFlags_smooth contDiffAt_fst contDiffAt_snd.fst).prodMk
    (projectFlags_smooth contDiffAt_fst contDiffAt_snd.snd))

attribute [local irreducible] flags projectFlags

theorem encode_smooth (z : Columns) (hd : denominator z.1 ≠ 0) :
    ContDiffAt ℝ ∞ encode z := by
  have k : ContDiffAt ℝ ∞ Prod.fst z := contDiffAt_fst
  have l : ContDiffAt ℝ ∞ Prod.snd z := contDiffAt_snd
  exact k.prodMk ((flags_smooth k l.fst hd).prodMk (flags_smooth k l.snd hd))

theorem flagSpeed_eq {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    flagSpeed x = fderiv ℝ encode (columns (x 0)) (frameSpeed x) := by
  have hd := (denominator_pos _ (x 0).hp).ne'
  have h := encode_smooth (columns (x 0)) hd
  have k := ((columns_smooth_iff x).mpr hx).differentiableAt (by simp)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 k.hasDerivAt).deriv

theorem frameSpeed_eq {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    frameSpeed x = fderiv ℝ decode (angularColumns (x 0)) (flagSpeed x) := by
  have h := (decode_smooth (angularColumns (x 0))).differentiableAt (by simp)
  have k := (angularColumns_smooth hx).differentiableAt (by simp)
  simpa only [frameSpeed, flagSpeed, Function.comp_def, decode_flags] using
    (h.hasFDerivAt.comp_hasDerivAt 0 k.hasDerivAt).deriv

theorem frameSpeed_iff {x y : ℝ → Frame ℝ} (hx : FrameCurve x) (hy : FrameCurve y)
    (h : x 0 = y 0) : frameSpeed x = frameSpeed y ↔ flagSpeed x = flagSpeed y := by
  constructor
  · intro e
    rw [flagSpeed_eq hx, flagSpeed_eq hy, h, e]
  · intro e
    rw [frameSpeed_eq hx, frameSpeed_eq hy, h, e]

end Hopf.Ambient.Cheeger
