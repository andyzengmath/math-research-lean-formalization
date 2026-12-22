module

public import Submersion.Factorization.Bony.Rotation

/-!
# Pasting without doubling the width

Away from the centers the chart is locally fixed. At a center
the two neighboring charts have the same rotated germ because
the weight is one on a neighborhood.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval.Windows Metric
open scoped Classical

variable {f σ : ℝ → ℝ} {n M : ℕ} {A c ε x z : ℝ} {T : Set ℝ} {F : ℝ → ℝ → ℂ}

theorem LiftAt.congr {u v : ℝ → ℂ} {R : ℝ} (h : LiftAt f n M A R u x)
    (e : v =ᶠ[𝓝 x] u) : LiftAt f n M A R v x :=
  ⟨h.smooth.congr_of_eventuallyEq e, by rw [e.eq_of_nhds, h.square], h.jets.congr e⟩

theorem Family.collar (u : Family f σ n M A T F) (g : Gauge σ) (a : 0 ≤ A)
    (e : ε ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ active σ) (hz : z ∈ active σ)
    (h : dist x z < ε*σ z) :
    ∀ y, dist y z < ε*σ z → LiftAt f n M (A*2^M) (σ z) (F x) y := by
  intro y hy
  have l := mul_le_mul_of_nonneg_right e.2 hz.2.le
  have near : dist y x < 2*σ x := by
    linarith only [h, hy, g.lip x hx.1 z hz.1, dist_triangle_right y x z, l, hz.2]
  have scale : σ x ≤ 2*σ z := by
    linarith only [g.lip z hz.1 x hx.1, dist_comm z x, h, l, hz.2]
  have b := u.valid x hx y near
  exact ⟨b.smooth, b.square,
    b.jets.adjust a hx.2.le hz.2.le (by norm_num : (1:ℝ) ≤ 2) scale⟩

def joint (M : ℕ) (σ : ℝ → ℝ) (ε : ℝ) (T : Set ℝ) (F : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  if h : ∃ z ∈ T, dist t z < ε*σ z then
    rotate M (σ h.choose) ε h.choose (F t) t
  else F t t

theorem joint_near (s : Collars (active σ) T (fun z ↦ ε*σ z))
    (hz : z ∈ T) (h : dist x z < ε*σ z) (M : ℕ) (F : ℝ → ℝ → ℂ) :
    joint M σ ε T F x = rotate M (σ z) ε z (F x) x := by
  have b : ∃ w ∈ T, dist x w < ε*σ w := ⟨z, hz, h⟩
  rw [joint, dite_eq_left b, s.unique b.choose_spec.1 b.choose_spec.2 hz h]

theorem joint_germ (s : Collars (active σ) T (fun z ↦ ε*σ z))
    (u : Family f σ n M A T F) (g : Gauge σ) (a : 0 ≤ A)
    (e : ε ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ active σ) (hz : z ∈ T)
    (h : dist x z < ε*σ z) :
    joint M σ ε T F =ᶠ[𝓝 x] rotate M (σ z) ε z (F x) := by
  have p := (s.sub hz).2
  rcases eq_or_ne x z with rfl | ne
  · filter_upwards [weights_center (mul_pos e.1 p) x,
      ball_mem_nhds x (mul_pos e.1 p), g.op.eventually_mem hx] with y w near hy
    rw [joint_near s hz near, rotate_center p w.2 (u.collar g a e hy hx near y near),
      rotate_center p w.2 (u.collar g a e hx hx h y near)]
  · have off : x ∈ active σ \ T := ⟨hx, s.off_center hz h ne⟩
    filter_upwards [u.fixed x off, isOpen_ball.eventually_mem (mem_ball.mpr h)] with y eq hy
    rw [joint_near s hz hy, eq]

theorem joint_outside (s : Collars (active σ) T (fun z ↦ ε*σ z))
    (u : Family f σ n M A T F) (e : 0 < ε) (hx : x ∈ active σ)
    (out : ¬∃ z ∈ T, dist x z < ε*σ z) : joint M σ ε T F =ᶠ[𝓝 x] F x := by
  have off := s.off hx out
  obtain ⟨r, p, b⟩ := Metric.mem_nhds_iff.mp (s.op.mem_nhds off)
  filter_upwards [u.fixed x off, ball_mem_nhds x (show 0 < r/2 by positivity)] with y eq hy
  rw [joint, eq]
  split
  · next m =>
    let w := m.choose
    have hw : w ∈ T := m.choose_spec.1
    have l : r ≤ dist w x := le_of_not_gt fun h ↦ (b (mem_ball.mpr h)).2 hw
    have bound : ε*σ w ≤ dist x w := le_of_not_gt fun h ↦ out ⟨w, hw, h⟩
    apply rotate_off (s.sub hw).2 e
    rw [mem_ball] at hy
    linarith only [l, bound, hy, dist_comm w x, dist_triangle_left x w y]
  · rfl

theorem glue (h : Cover f σ n M A c) (a : 0 ≤ A) (p : 0 < c)
    (pn : 1 ≤ n) (le : n ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ G, ∀ x ∈ active σ, LiftAt f n M B (σ x) G x := by
  have k : 0 ≤ A*2^M := by positivity
  obtain ⟨ε, e, B, b, adjust⟩ := rotation pn le (by positivity : 0 ≤ A*2^M*2^M) p
  obtain ⟨T, sep, high, mesh⟩ := packing h e
  obtain ⟨F, u⟩ := family h a sep mesh
  refine ⟨max (B*2^M) (A*2^M), by positivity, joint M σ ε T F, ?_⟩
  intro x hx
  by_cases near : ∃ z ∈ T, dist x z < ε*σ z
  · obtain ⟨z, hz, q⟩ := near
    have mem := sep.sub hz
    have bnd := u.collar h.gauge k e hx mem q
    have v := (adjust mem.2 (high z hz) bnd q).congr (joint_germ sep u h.gauge k e hx hz q)
    have scale : σ z ≤ 2*σ x := by
      linarith only [h.gauge.lip x hx.1 z mem.1, q,
        mul_le_mul_of_nonneg_right e.2 mem.2.le, mem.2]
    have ctrl := v.jets.adjust b mem.2.le hx.2.le (by norm_num : (1:ℝ) ≤ 2) scale
    exact ⟨v.smooth, v.square, ctrl.weaken hx.2.le (le_max_left _ _)⟩
  · have v := (u.valid x hx x (by rw [dist_self]; linarith [hx.2])).congr
      (joint_outside sep u e.1 hx near)
    exact ⟨v.smooth, v.square, v.jets.weaken hx.2.le (le_max_right _ _)⟩

end Submersion.Factorization.Bony
