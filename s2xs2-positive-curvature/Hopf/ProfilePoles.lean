import Hopf.LatitudeCalculus
import Hopf.AreaScreen
import Hopf.SurfaceLatitude
import Hopf.TorusFamily

/-!
# Angular coordinates with a moving north-pole axis

Reflecting in the plane normal to `m + eC` transports the horizontal plane onto
the plane normal to `m`. Composed with reflection in the horizontal plane, it is a rotation
sending `eC` to `m`. At the north pole it fixes the equatorial circle pointwise.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction
open Cheeger Deformation

private def radicand (x : Four) : ℝ := 1 - x.2.2.1 ^ 2 - x.2.2.2 ^ 2

private def poleAxis (x : Four) : V3 ℝ := (x.2.2.1, x.2.2.2, √(radicand x))

private def carry (m p : V3 ℝ) : V3 ℝ :=
  p - (dot (m + eC) p / (1 + m.2.2)) • (m + eC)

/-- The longitudes are taken in the transported horizontal orthonormal frame. -/
def polar (x : Four) : Anchor :=
  let m := poleAxis x
  let p := Surface.belt (x.1, x.2.1)
  ((carry m p.1, carry m p.2), m)

private theorem polar_zero (u v : ℝ) :
    polar (u, v, 0, 0) = (Surface.belt (u, v), eC) := by
  ext <;> simp [polar, carry, poleAxis, radicand, Surface.belt, dot, eC]

theorem polar_pole {z : Anchor} (hz : z ∈ anchors) (hp : z.2 = eC) :
    ∃ u v : ℝ, polar (u, v, 0, 0) = z := by
  obtain ⟨p, m⟩ := z
  change m = eC at hp
  subst m
  obtain ⟨hunit, _, hx, hy⟩ := hz
  obtain ⟨⟨u, v⟩, huv⟩ := Surface.exists_belt hunit hx hy
  exact ⟨u, v, (polar_zero _ _).trans (congrArg (·, eC) huv)⟩

private theorem carry_laws {m : V3 ℝ} (hm : dot m m = 1) (hd : 1 + m.2.2 ≠ 0) :
    (∀ p, dot m (carry m p) = -p.2.2) ∧
      ∀ p q, dot (carry m p) (carry m q) = dot p q := by
  let n := m + eC
  have hmn : dot m n = 1 + m.2.2 := by
    dsimp [n, dot, eC]
    dsimp [dot] at hm
    linarith only [hm]
  have hnn : dot n n = 2 * (1 + m.2.2) := by
    dsimp [n, dot, eC]
    dsimp [dot] at hm
    linarith only [hm]
  have h (p q : V3 ℝ) : dot p (carry m q) = dot p q - (dot n q / (1 + m.2.2)) * dot p n := by
    change dot p (q - (dot n q / (1 + m.2.2)) • n) = _
    generalize dot n q / (1 + m.2.2) = r
    simp [dot]
    ring
  constructor
  · intro p
    rw [h, hmn, div_mul_cancel₀ _ hd]
    dsimp [n, dot, eC]
    ring
  · intro p q
    rw [h, dot_comm (carry m p) q, h, dot_comm (carry m p) n, h, hnn,
      dot_comm q p, dot_comm q n]
    field_simp
    ring

private theorem smooth_polar {x : Four} (hx : 0 < radicand x) : ContDiffAt ℝ ∞ polar x := by
  have hr : ContDiffAt ℝ ∞ radicand x := by unfold radicand; fun_prop
  have hm : ContDiffAt ℝ ∞ poleAxis x :=
    (contDiffAt_snd.snd.fst).prodMk (contDiffAt_snd.snd.snd.prodMk (hr.sqrt hx.ne'))
  have hd : 1 + (poleAxis x).2.2 ≠ 0 := by dsimp [poleAxis]; positivity
  have hp : ContDiffAt ℝ ∞ (fun x : Four ↦ Surface.belt (x.1, x.2.1)) x := by fun_prop
  have hc {q : Four → V3 ℝ} (hq : ContDiffAt ℝ ∞ q x) :
      ContDiffAt ℝ ∞ (fun y ↦ carry (poleAxis y) (q y)) x := by
    unfold carry
    fun_prop (disch := assumption)
  exact ((hc hp.fst).prodMk (hc hp.snd)).prodMk hm

theorem polar_laws (u v : ℝ) : ∀ᶠ x : Four in 𝓝 (u, v, 0, 0),
    ContDiffAt ℝ ∞ polar x ∧ polar x ∈ anchors ∧
    (polar x).2 = (x.2.2.1, x.2.2.2, Real.sqrt (1 - x.2.2.1 ^ 2 - x.2.2.2 ^ 2)) ∧
    dot (polar x).1.1 (polar x).1.2 = Real.cos (x.2.1 - x.1) := by
  have hr : Continuous radicand := by unfold radicand; fun_prop
  have hpos : 0 < radicand (u, v, 0, 0) := by norm_num [radicand]
  filter_upwards [continuousAt_const.eventually_lt hr.continuousAt hpos] with x hx
  have hm : dot (poleAxis x) (poleAxis x) = 1 := by
    dsimp [poleAxis, dot]
    unfold radicand at hx ⊢
    nlinarith only [Real.sq_sqrt hx.le]
  have hd : 1 + (poleAxis x).2.2 ≠ 0 := by dsimp [poleAxis]; positivity
  obtain ⟨horth, hiso⟩ := carry_laws hm hd
  let p := Surface.belt (x.1, x.2.1)
  have hp := Surface.belt_unit (x.1, x.2.1)
  exact ⟨smooth_polar hx, ⟨⟨(hiso p.1 p.1).trans hp.1, (hiso p.2 p.2).trans hp.2⟩,
    hm, (horth p.1).trans (neg_zero), (horth p.2).trans (neg_zero)⟩, rfl,
    (hiso p.1 p.2).trans (Surface.dot_belt _)⟩

private theorem angular_speed {r t : ℝ}
    (h : ((-Real.sin t * r, Real.cos t * r, 0) : V3 ℝ) = 0) : r = 0 := by
  have hs : -Real.sin t * r = 0 := congrArg Prod.fst h
  have hc : Real.cos t * r = 0 := congrArg (fun w : V3 ℝ ↦ w.2.1) h
  linear_combination -Real.sin t * hs + Real.cos t * hc - r * Real.sin_sq_add_cos_sq t

theorem polar_injective (u v : ℝ) : Function.Injective (fderiv ℝ polar (u, v, 0, 0)) := by
  let x : Four := (u, v, 0, 0)
  let D := fderiv ℝ polar x
  have hD : HasFDerivAt polar D x := ((polar_laws u v).self_of_nhds.1.differentiableAt
    (by simp)).hasFDerivAt
  change Function.Injective D
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨a, b, c, d⟩ hw
  -- The first two coordinates of the output axis recover both tilt velocities.
  have tilt := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd
  have hc := DFunLike.congr_fun (hD.snd.fst.unique tilt.fst) (a, b, c, d)
  have hd := DFunLike.congr_fun (hD.snd.snd.fst.unique tilt.snd) (a, b, c, d)
  change (D (a, b, c, d)).2.1 = c at hc
  change (D (a, b, c, d)).2.2.1 = d at hd
  rw [hw] at hc hd
  change 0 = c at hc
  change 0 = d at hd
  subst c
  subst d
  -- On the horizontal slice, the base-point map is precisely the old equatorial belt.
  have fstD := hasFDerivAt_fst (𝕜 := ℝ) (p := (u, v))
  have sndD := hasFDerivAt_snd (𝕜 := ℝ) (p := (u, v))
  have zeroD := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (u, v)
  have incl := fstD.prodMk (sndD.prodMk (zeroD.prodMk zeroD))
  have hb := hD.fst.comp (u, v) incl
  have he : Surface.belt =ᶠ[𝓝 (u, v)] _ :=
    Filter.Eventually.of_forall fun y ↦ (congrArg Prod.fst (polar_zero y.1 y.2)).symm
  have hv := DFunLike.congr_fun (hb.congr_of_eventuallyEq he).fderiv (a, b)
  change Surface.d (a, b) Surface.belt (u, v) = (D (a, b, 0, 0)).1 at hv
  rw [hw, Surface.d_belt] at hv
  exact Prod.ext (angular_speed (congrArg Prod.fst hv))
    (Prod.ext (angular_speed (congrArg Prod.snd hv)) rfl)

end Hopf.Ambient.Reduction
