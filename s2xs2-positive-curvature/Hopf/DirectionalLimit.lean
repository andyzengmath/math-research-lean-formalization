import Hopf.TransverseScale
import Hopf.InteriorCurvature
import Hopf.AnchorLimits

/-!
# The comparison after blowing up a flat plane over a noncollinear base

First take the scaled limit with the angular frame fixed. The intermediate
points may vary with the scale. At scale zero the divided expression is
independent of both points.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

theorem segment_near (x : Frame ℝ) :
    ∀ᶠ a : Columns × Columns in 𝓝 (columns x,0), goodSegment a.1 a.2 := by
  obtain ⟨d, hd, good⟩ := Metric.eventually_nhds_iff.mp (usable_near x)
  filter_upwards [Metric.ball_mem_nhds (columns x, (0 : Columns)) hd] with p hp
  intro s hs
  apply good (y := (p.1,s • p.2))
  have h : dist p.1 (columns x) < d ∧ ‖p.2‖ < d := by
    rwa [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hp
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact ⟨h.1, (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h.2⟩

theorem segment_end {q w : Columns} (h : goodSegment q w) : usable q w := by
  simpa only [one_smul] using h 1 (right_mem_Icc.mpr zero_le_one)

private theorem limit_sign {f : ℝ → ℝ × ℝ → ℝ}
    (e : ∀ r, f 0 r = f 0 0)
    (c : ∀ r ∈ timeSquare, ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ f z.1 z.2) (0,r))
    (h : ∀ᶠ t in 𝓝 0, ∃ r ∈ timeSquare, 0 ≤ t^4 * f t r) : 0 ≤ f 0 0 := by
  by_contra! neg
  have compact : IsCompact timeSquare := isCompact_Icc.prod isCompact_Icc
  have lt : ∀ᶠ t in 𝓝 0, ∀ r ∈ timeSquare, f t r < 0 :=
    compact.eventually_forall_of_forall_eventually (P := fun t r ↦ f t r < 0)
      (fun r hr ↦ (c r hr).eventually_lt continuousAt_const ((e r).trans_lt neg))
  obtain ⟨δ, hd, step⟩ := Metric.eventually_nhds_iff.mp (lt.and h)
  obtain ⟨a, r, hr, b⟩ := step (y := δ/2)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)] using half_lt_self hd)
  exact (not_lt_of_ge b) (mul_neg_of_pos_of_neg (by positivity) (a r hr))

attribute [local irreducible] sec displace fixedFactor movingExcess baseTilt

private theorem comparison_near {x : Frame ℝ} (hc : |dot x.p.1 x.p.2| < 1)
    (k : ℝ) (b : Columns) :
    ∀ᶠ h : ℝ in 𝓝 0, Admissible (h*k) 0 ∧ goodSegment (columns x) (h^2 • b) ∧
      ∃ y : Frame ℝ, displace (columns x) (h^2 • b) = columns y ∧
        18 * sec 0 0 y / 2048 + (h*k)^4 * baseTilt y.p / 4 ≤ 18 * sec (h*k) 0 y := by
  let c := (|dot x.p.1 x.p.2| + 1) / 2
  have hi : |dot x.p.1 x.p.2| < c := by dsimp only [c]; linarith only [hc]
  have hu : c < 1 := by dsimp only [c]; linarith only [hc]
  obtain ⟨d, hd, cmp⟩ := interior_compare ((abs_nonneg _).trans hi.le) hu
  let y := fun h : ℝ ↦ displace (columns x) (h^2 • b)
  have e : y 0 = columns x := by simp [y, displace_zero]
  have sy : ContDiffAt ℝ ∞ y 0 :=
    smooth_displace contDiffAt_const ((contDiffAt_id.pow 2).smul contDiffAt_const)
      (by simpa using (center_usable x).1)
  have hy : ∀ᶠ h : ℝ in 𝓝 0, |dot (y h).1.1 (y h).1.2| < c :=
    (smooth_dot sy.fst.fst sy.fst.snd).continuousAt.abs.eventually_lt continuousAt_const
      (by rw [e]; exact hi)
  have ht : ∀ᶠ h : ℝ in 𝓝 0, |h*k| < d :=
    (continuousAt_id.mul continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa using hd)
  have hs : Tendsto (fun h : ℝ ↦ (columns x,h^2 • b)) (𝓝 0) (𝓝 (columns x,0)) := by
    have a : ContinuousAt (fun h : ℝ ↦ (columns x,h^2 • b)) 0 := by fun_prop
    simpa using a.tendsto
  filter_upwards [hy, ht, hs.eventually (segment_near x)] with h hc' ht' good
  obtain ⟨w, hw⟩ := displace_frame (q := columns x) x.hp (segment_end good)
  have he : |dot w.p.1 w.p.2| < c := by
    rw [show y h = columns w from hw] at hc'
    exact hc'
  obtain ⟨m, hm⟩ := interior_anchor w.hp (he.trans hu)
  obtain ⟨ha, step⟩ := cmp _ ht'
  refine ⟨ha, good, w, hw, ?_⟩
  rw [baseTilt_eq hm (he.trans hu)]
  exact step w m hm he.le

private theorem displaced_tilt {x : Frame ℝ} (hc : |dot x.p.1 x.p.2| < 1) (b : Columns) :
    ContinuousAt (fun t : ℝ ↦ baseTilt (displace (columns x) (t^2 • b)).1) 0 := by
  have s : ContDiffAt ℝ ∞ (fun t : ℝ ↦ displace (columns x) (t^2 • b)) 0 :=
    smooth_displace contDiffAt_const ((contDiffAt_id.pow 2).smul contDiffAt_const)
      (by simpa using (center_usable x).1)
  have e : (displace (columns x) ((0 : ℝ)^2 • b)).1 = x.p := by
    simp only [zero_pow (by decide : 2 ≠ 0), zero_smul, displace_zero]
    rfl
  exact (baseTilt_continuous hc).comp_of_eq s.fst.continuousAt e

private theorem continuous_excess {x : Frame ℝ} {m : Vec} (hz : (x.p,m) ∈ anchors)
    (k : ℝ) (b : Columns) (r : ℝ × ℝ) :
    ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ movingExcess (columns x) y.1 k b y.2 +
      k^4 * fixedFactor (y.1*k) (x.p,m)) (0,r) := by
  have hh : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ y.1) (0,r) := contDiffAt_fst
  have ht : Admissible ((0 : ℝ)*k) 0 := by simpa using admissible_zero
  have a := smooth_movingExcess (contDiffAt_const (c := columns x)) hh (contDiffAt_const (c := k))
    (contDiffAt_const (c := b)) contDiffAt_snd x.hp (center_usable x) ht rfl
  have d := (smooth_fixedFactor ht hz).comp (0,r)
    ((hh.mul (contDiffAt_const (c := k))).prodMk (contDiffAt_const (c := (x.p,m))))
  exact a.continuousAt.add (continuousAt_const.mul d.continuousAt)

/-- The leading comparison, for every displacement and either sign of time.
Only the center has to be over the open cosine interval. -/
theorem directional_interior {x : Frame ℝ} {m : Vec} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v)
    (hc : |dot x.p.1 x.p.2| < 1) (k : ℝ) (b : Columns) :
    k^4 * tiltSq (x.p,m) / 4 ≤
      movingExcess (columns x) 0 k b 0 + k^4 * fixedFactor 0 (x.p,m) := by
  let q := columns x
  let z : Anchor := (x.p,m)
  have hz : z ∈ anchors := ⟨x.hp,hm,hp⟩
  let p := fun h : ℝ ↦ (displace q (h^2 • b)).1
  have ep : p 0 = x.p := by
    simp only [p, q, zero_pow (by decide : 2 ≠ 0), zero_smul, displace_zero]
    rfl
  let f (h : ℝ) (r : ℝ × ℝ) :=
    movingExcess q h k b r + k^4 * fixedFactor (h*k) z - k^4 * baseTilt (p h) / 4
  have e (r : ℝ × ℝ) : f 0 r = f 0 0 := by
    dsimp only [f]
    rw [movingExcess_zero q k b r]
  have c (r : ℝ × ℝ) (_ : r ∈ timeSquare) :
      ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ f y.1 y.2) (0,r) := by
    have d : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ baseTilt (p y.1)) (0,r) :=
      (displaced_tilt hc b).comp (f := Prod.fst) (x := (0,r)) continuousAt_fst
    exact (continuous_excess (x := x) (m := m) hz k b r).sub
      ((continuousAt_const.mul d).div_const 4)
  have le : ∀ᶠ h : ℝ in 𝓝 0, ∃ r ∈ timeSquare, 0 ≤ h^4 * f h r := by
    filter_upwards [comparison_near hc k b] with h hh
    obtain ⟨ht, hs, y, hy, hi⟩ := hh
    obtain ⟨r, hr, E⟩ := transverse_exact hm hp hu hv ht b hs hy
    refine ⟨r, hr, ?_⟩
    have a : p h = y.p := congrArg Prod.fst hy
    dsimp only [f, q, z]
    rw [a, mul_sub, ← E]
    linarith only [hi]
  have L := limit_sign e c le
  dsimp only [f] at L
  rw [zero_mul, ep, baseTilt_eq (z := z) hz hc] at L
  exact sub_nonneg.mp L

end Hopf.Ambient.Deformation
