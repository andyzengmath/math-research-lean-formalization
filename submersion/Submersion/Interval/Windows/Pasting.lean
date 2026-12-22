module

public import Submersion.Interval.Windows.Profile

/-!
# Pasting one disjoint family of local pairs into a prior pair

At a center the old field is unused throughout a neighborhood.
Outside the disjoint balls an open neighborhood missing the centers
suffices to identify the field with the old pair padded by zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Metric
open scoped Classical

variable {U T : Set ℝ} {R : ℝ → ℝ} {x z K W r : ℝ} {m n d j M : ℕ}

def Apart (R : ℝ → ℝ) (x y : ℝ) := R x + R y ≤ dist x y

structure Collars (U T : Set ℝ) (R : ℝ → ℝ) : Prop where
  sub : T ⊆ U
  op : IsOpen (U \ T)
  pos : ∀ z ∈ T, 0 < R z
  separate : T.Pairwise (Apart R)

theorem Collars.unique (c : Collars U T R) (hz : z ∈ T) (hx : dist x z < R z)
    {y : ℝ} (hy : y ∈ T) (h : dist x y < R y) : z = y := by
  by_contra ne
  have d := c.separate hz hy ne
  unfold Apart at d
  linarith only [hx, h, d, dist_triangle_left z y x]

theorem Collars.off_center (c : Collars U T R) (hz : z ∈ T) (hx : dist x z < R z)
    (ne : x ≠ z) : x ∉ T :=
  fun h ↦ ne (c.unique h (by simpa using c.pos x h) hz hx)

theorem Collars.off (c : Collars U T R) (hx : x ∈ U)
    (out : ¬∃ z ∈ T, dist x z < R z) : x ∈ U \ T :=
  ⟨hx, fun h ↦ out ⟨x, h, by simpa using c.pos x h⟩⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : ℝ → Rows H d} {F : ℝ → Pair H d n} {G : ℝ → ℝ → Pair H d m}

theorem Good.congr {G : ℝ → Pair H d n} (h : Good X F x) (e : G =ᶠ[𝓝 x] F) :
    Good X G x :=
  ⟨h.smooth.congr_of_eventuallyEq e, by rw [e.eq_of_nhds]; exact h.rep⟩

def blend (F : ℝ → Pair H d n) (G : ℝ → Pair H d m) (z r t : ℝ) :=
  cat (away z r t • F t, near z r t • G t)

def paste (T : Set ℝ) (R : ℝ → ℝ) (F : ℝ → Pair H d n)
    (G : ℝ → ℝ → Pair H d m) (x : ℝ) : Pair H d (n+m) :=
  if h : ∃ z ∈ T, dist x z < R z then blend F (G h.choose) h.choose (R h.choose) x
  else cat (F x, 0)

theorem Collars.local_eq (c : Collars U T R) (hz : z ∈ T) (hx : dist x z < R z) :
    paste T R F G =ᶠ[𝓝 x] blend F (G z) z (R z) := by
  filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr hx)] with y hy
  have e : ∃ w ∈ T, dist y w < R w := ⟨z, hz, hy⟩
  rw [paste, dite_eq_left e, c.unique e.choose_spec.1 e.choose_spec.2 hz (mem_ball.mp hy)]

theorem Collars.outside_eq (c : Collars U T R) (hx : x ∈ U)
    (out : ¬∃ z ∈ T, dist x z < R z) :
    paste T R F G =ᶠ[𝓝 x] fun y ↦ cat (F y, (0 : Pair H d m)) := by
  obtain ⟨ε, p, b⟩ := Metric.mem_nhds_iff.mp (c.op.mem_nhds (c.off hx out))
  filter_upwards [ball_mem_nhds x (show 0 < ε/2 by positivity)] with y hy
  rw [mem_ball] at hy
  unfold paste
  split
  · next e =>
    let w := e.choose
    have hw : w ∈ T := e.choose_spec.1
    have l : ε ≤ dist w x := le_of_not_gt fun h ↦ (b (mem_ball.mpr h)).2 hw
    have r : R w ≤ dist x w := le_of_not_gt fun h ↦ out ⟨w, hw, h⟩
    have far : R w/2 ≤ dist y w := by
      linarith only [l, hy, r, dist_comm w x, dist_triangle_left x w y]
    obtain ⟨a, g⟩ := weights_off (c.pos w hw) far
    change blend F (G w) w (R w) y = _
    rw [blend, a, g, one_smul, zero_smul]
  · rfl

theorem Collars.local_data (c : Collars U T R) (p : Profiles j W)
    (le : j ≤ M) (k : 0 ≤ K) (hz : z ∈ T) (hx : dist x z < R z)
    (fresh : Good X (G z) x ∧ Control j M K (R z) (G z) x)
    (prior : x ≠ z → Good X F x ∧ Control j M K (R z) F x) :
    Good X (paste T R F G) x ∧ Control j M (cost j W K) (R z) (paste T R F G) x := by
  have eq := c.local_eq (F := F) (G := G) hz hx
  have r := c.pos z hz
  have b := k.trans (p.ge k)
  by_cases ne : x = z
  · subst x
    have e : paste T R F G =ᶠ[𝓝 z] fun t ↦ cat ((0 : Pair H d n), G z t) := by
      apply eq.trans
      filter_upwards [weights_center r z] with y hy
      rw [blend, hy.1, hy.2, zero_smul, one_smul]
    have s : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : Pair H d n)) z := contDiffAt_const
    have g : Good X (fun t ↦ cat ((0 : Pair H d n), G z t)) z :=
      ⟨cat_smooth s fresh.1.smooth, cat_second fresh.1.rep⟩
    exact ⟨g.congr e, (cat_control s fresh.1.smooth (control_zero b r.le)
      (fresh.2.weaken r.le (p.ge k))).congr e⟩
  obtain ⟨old, ctrl⟩ := prior ne
  have s := ((weight_smooth smooth_outside z (R z)).contDiffAt (x := x)).smul old.smooth
  have t := ((weight_smooth smooth_inside z (R z)).contDiffAt (x := x)).smul fresh.1.smooth
  have g : Good X (blend F (G z) z (R z)) x :=
    ⟨cat_smooth s t, cat_weighted old.rep fresh.1.rep (weights_sq _ _ _)⟩
  have w := zero_le_one.trans p.pos
  exact ⟨g.congr eq, (cat_control s t
    (ctrl.weight old.smooth k w r hx le smooth_outside p.prior)
    (fresh.2.weight fresh.1.smooth k w r hx le smooth_inside p.fresh)).congr eq⟩

theorem Collars.outside_data (c : Collars U T R) (G : ℝ → ℝ → Pair H d m) (k : 0 ≤ K)
    (hx : x ∈ U) (out : ¬∃ z ∈ T, dist x z < R z) (q : 0 ≤ r)
    (prior : Good X F x ∧ Control j M K r F x) :
    Good X (paste T R F G) x ∧ Control j M K r (paste T R F G) x := by
  have eq := c.outside_eq (F := F) (G := G) hx out
  have s : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : Pair H d m)) x := contDiffAt_const
  have g : Good X (fun t ↦ cat (F t, (0 : Pair H d m))) x :=
    ⟨cat_smooth prior.1.smooth s, cat_first prior.1.rep⟩
  exact ⟨g.congr eq, (cat_control prior.1.smooth s prior.2 (control_zero k q)).congr eq⟩

end Submersion.Interval.Windows
