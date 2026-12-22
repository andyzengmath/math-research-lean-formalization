module

public import Submersion.Interval.Preparation.Extraction

/-!
# Stability of normalized lower jets under root extraction

The quotient by a factor near the origin is uniformly close to division
at the origin of the same degree. The comparison holds on a fixed box
for all the lower divided differences required at the next step.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a x z b B d : ℝ} {f g h : ℝ → ℝ} {m j : ℕ}

theorem cut_combo (sf : ContDiffOn ℝ ∞ f (box a)) (sg : ContDiffOn ℝ ∞ g (box a))
    (sh : ContDiffOn ℝ ∞ h (box a)) (eq : ∀ y ∈ box a, f y = g y + b * h y)
    (hz : z ∈ box a) (j : ℕ) :
    ∀ x ∈ box a, cut z j f x = cut z j g x + b * cut z j h x := by
  induction j with
  | zero => exact eq
  | succ j ih =>
    rw [cut_succ z j f]
    apply cut_unique (cut_smooth sf hz _) hz
      (((cut_smooth sg hz (j+1)).continuousOn).add
        (continuousOn_const.mul (cut_smooth sh hz (j+1)).continuousOn))
    intro y hy
    rw [ih y hy, ih z hz]
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination cut_shift sg hz j y hy + b * cut_shift sh hz j y hy

theorem cut_quad (sf : ContDiffOn ℝ ∞ f (box a)) (sg : ContDiffOn ℝ ∞ g (box a))
    (eq : ∀ y ∈ box a, f y = quad z b y * g y) (pa : 0 < a)
    (j : ℕ) (x) (hx : x ∈ box a) :
    cut 0 (j+2) f x - cut 0 j g x =
      (z^2 + b^2) * cut 0 (j+2) g x - 2 * z * cut 0 (j+1) g x := by
  let u (t : ℝ) := (t-z) * g t
  let v (t : ℝ) := (t-z) * u t
  have su : ContDiffOn ℝ ∞ u (box a) := (contDiffOn_id.sub contDiffOn_const).mul sg
  have sv : ContDiffOn ℝ ∞ v (box a) := (contDiffOn_id.sub contDiffOn_const).mul su
  have val (y) (hy : y ∈ box a) : f y = v y + b^2 * g y := by
    rw [eq y hy, quad]
    unfold v u
    ring
  have hu (t) (_ : t ∈ box a) : u t = 0 + (t-z) * g t := (zero_add _).symm
  have hv (t) (_ : t ∈ box a) : v t = 0 + (t-z) * u t := (zero_add _).symm
  have p := center_mem pa
  rw [cut_combo sf sv sg val p (j+2) x hx, cut_affine sv su hv p (j+1) x hx,
    cut_affine su sg hu p j x hx, cut_affine su sg hu p (j+1) x hx]
  ring

theorem linear_close (sf : ContDiffOn ℝ ∞ f (box a)) (bg : Bound (box a) m g B)
    (eq : ∀ y ∈ box a, f y = (y-z) * g y) (pa : 0 < a) (hz : z ∈ box d)
    (hj : j+1 ≤ m) (hx : x ∈ box a) :
    ‖cut 0 (j+1) f x - cut 0 j g x‖ ≤ 4 * d * B := by
  have e (t) (ht : t ∈ box a) : f t = 0 + (t-z)*g t := (eq t ht).trans (zero_add _).symm
  rw [cut_affine sf bg.on e (center_mem pa) j x hx, add_sub_cancel_left, zero_sub,
    norm_mul, norm_neg, Real.norm_eq_abs z]
  have pd := (abs_nonneg _).trans_lt (abs_lt.mpr hz)
  exact mul_le_mul (by linarith [abs_lt.mpr hz]) (cut_val bg (center_mem pa) hx hj)
    (norm_nonneg _) (by positivity)

theorem quadratic_close (sf : ContDiffOn ℝ ∞ f (box a)) (bg : Bound (box a) m g B)
    (eq : ∀ y ∈ box a, f y = quad z b y * g y) (pa : 0 < a)
    (hz : z ∈ box d) (hb : b ∈ Ioo (0:ℝ) d) (ld : d ≤ 1)
    (hj : j+2 ≤ m) (hx : x ∈ box a) :
    ‖cut 0 (j+2) f x - cut 0 j g x‖ ≤ 4 * d * B := by
  have pd := hb.1.trans hb.2
  have hz' := (abs_lt.mpr hz).le
  have z2 : z^2 ≤ d := by
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz'.trans ld)).trans hz'
  have b2 : b^2 ≤ d := by
    rw [sq]
    exact (mul_le_of_le_one_left hb.1.le (hb.2.le.trans ld)).trans hb.2.le
  have zle : ‖z^2+b^2‖ ≤ 2*d := by
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith
  have hi : ‖2*z‖ ≤ 2*d := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Real.norm_eq_abs z]
    linarith
  rw [cut_quad sf bg.on eq pa j x hx]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have step (n) (hn : n ≤ m) := cut_val bg (center_mem pa) hx hn
  linarith only [mul_le_mul zle (step (j+2) hj) (norm_nonneg _) (by positivity),
    mul_le_mul hi (step (j+1) (by omega)) (norm_nonneg _) (by positivity)]

theorem choose_radius {c r : ℝ} (pc : 0 < c) (pr : 0 < r) (B : ℝ) :
    ∃ d ∈ Ioo (0:ℝ) r, 4 * d * B ≤ c := by
  have cont : ContinuousAt (fun t : ℝ ↦ 4 * t * B) 0 := by fun_prop
  have near := cont.eventually (gt_mem_nhds (show 4 * 0 * B < c by simpa using pc))
  have good : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r := Ioo_mem_nhdsGT pr
  obtain ⟨d, hd, l⟩ := (good.and (near.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d, hd, l.le⟩

end Submersion.Interval.Local.Preparation
