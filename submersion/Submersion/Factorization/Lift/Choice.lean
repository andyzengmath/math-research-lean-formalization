module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Submersion.Factorization.Lift.Tail

/-!
# One sign of the amplitude imbalance on each high-speed interval

Use an entry of maximal derivative at x. The nearest zero in its
dominance interval is interior, by minimizing the square. The whole
high-speed component lies strictly inside the same dominance interval.
The estimates at that single zero therefore decide the component.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ ε x y d : ℝ} {F : Fin p → Fin q → ℝ → ℝ} {i : Fin p} {j : Fin q}

def zone (F : Fin p → Fin q → ℝ → ℝ) (ε : ℝ) :=
  {x ∈ Ioo 0 ε | 100 * count p q * mag F x < energy (vel F) x}

theorem zone_nhds (h : Tail F δ ε) (hx : x ∈ zone F ε) : zone F ε ∈ 𝓝 x := by
  have m := isOpen_Ioo.mem_nhds (h.sub hx.1)
  have left := (mag_smooth h.curve).contDiffAt m
  have right := (energy_smooth (vel_smooth h.curve)).contDiffAt
    (isOpen_Ioo.mem_nhds (on_tail h.curve (h.sub hx.1)))
  exact inter_mem (isOpen_Ioo.mem_nhds hx.1)
    ((continuousAt_const.mul left.continuousAt).eventually_lt right.continuousAt hx.2)

theorem off_zone (hx : x ∈ Ioo 0 ε) (h : x ∉ zone F ε) : Slow F x ∧ Slow (rev F) x := by
  have e : mag (vel F) x ^ 2 ≤ 100 * count p q * mag F x := by
    rw [mag_sq]
    exact le_of_not_gt fun g ↦ h ⟨hx, g⟩
  refine ⟨slow_small e, slow_small ?_⟩
  rw [show vel (rev F) = rev (vel F) from rfl, mag_rev, mag_rev, count_rev]
  exact e

variable [NeZero p] [NeZero q]

theorem Window.small (w : Window F δ (band x d) d i j) {z : ℝ} (hz : z ∈ band x d)
    (big : z ∈ zone F ε) : 100 * mag F z < 4 * d ^ 2 := by
  apply (mul_lt_mul_iff_of_pos_left (count_pos (p := p) (q := q))).mp
  have b := mag_le (w.speed z hz)
  rw [mag_sq] at b
  linarith only [big.2, b]

theorem Window.root (w : Window F δ (band x d) d i j) (hx : x ∈ zone F ε) :
    ∃ t ∈ band x d, F i j t = 0 := by
  have xc := center x w.pos
  have sc := ((w.curve.smooth i j).mono (w.sub.trans (on_tail w.curve))).continuousOn
  obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMinOn ⟨x, xc⟩ (sc.pow 2)
  have le : |F i j t| ≤ |F i j x| := sq_le_sq.mp (m xc)
  have bound : |t - x| < d / 4 := by
    apply (mul_lt_mul_iff_of_pos_left w.pos).mp
    linarith only [w.sep x xc t ht, abs_sub (F i j t) (F i j x), le,
      entry_le F x i j, w.small xc hx, sq_pos_of_pos w.pos]
  have a := abs_lt.mp bound
  have near : band x d ∈ 𝓝 t := Icc_mem_nhds (by linarith : x - d / 4 < t)
    (by linarith : t < x + d / 4)
  have e := (m.isLocalMin near).deriv_eq_zero
  rw [((df w.curve (w.sub ht) i j).pow 2).deriv] at e
  have nz : vel F i j t ≠ 0 := abs_pos.mp (by linarith only [w.lower t ht, w.pos])
  refine ⟨t, ht, ?_⟩
  simpa [nz] using e

theorem Window.contains (w : Window F δ (band x d) d i j) (h : uIcc x y ⊆ zone F ε) :
    y ∈ band x d := by
  by_contra hy
  have far := lt_of_not_ge (mt band_mem.mpr hy)
  have c : ContinuousOn (fun z ↦ |z - x|) (uIcc x y) := by fun_prop
  obtain ⟨z, hz, e⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc c
    (show d / 4 ∈ Icc |x - x| |y - x| by simp only [sub_self, abs_zero]; exact
      ⟨div_nonneg w.pos.le (by norm_num), far.le⟩)
  have mem := band_mem.mpr (show |z - x| ≤ d / 4 from e.le)
  have xc := center x w.pos
  have b := w.sep x xc z mem
  rw [show |z - x| = d / 4 from e] at b
  linarith only [b, abs_sub (F i j z) (F i j x), entry_le F z i j, entry_le F x i j,
    w.small xc (h left_mem_uIcc), w.small mem (h hz), sq_pos_of_pos w.pos]

/-- Two points of the same component cannot force opposite choices. -/
theorem compatible (h : Tail F δ ε) (sub : uIcc x y ⊆ zone F ε) :
    Slow F y ∨ Slow (rev F) x := by
  have hx := sub left_mem_uIcc
  obtain ⟨⟨i, j⟩, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin p × Fin q ↦ |vel F ij.1 ij.2 x|) Finset.univ_nonempty
  let d := |vel F i j x|
  have maxd (a k) : |vel F a k x| ≤ d := hi (a, k) (Finset.mem_univ _)
  have hd : 0 < d := by
    by_contra! neg
    have b := mag_le (fun a k ↦ (maxd a k).trans neg)
    rw [mag_sq] at b
    have e := mag_pos h.curve (h.sub hx.1)
    have cp := count_pos (p := p) (q := q)
    have ep : 0 < 100 * count p q * mag F x := by positivity
    linarith only [b, hx.2, ep]
  have w := h.window hx.1 hd (i := i) (j := j) rfl maxd
  obtain ⟨t, ht, z⟩ := w.root hx
  rcases row_or_column h.curve (w.sub ht) z with row | col
  · exact Or.inl (w.propagate ht row y (w.contains sub))
  · exact Or.inr (w.flip.propagate ht col x (center x hd))

def rightLarge (F : Fin p → Fin q → ℝ → ℝ) (ε x : ℝ) : Prop :=
  ∀ y, uIcc x y ⊆ zone F ε → Slow F y

theorem rightLarge.valid (h : Tail F δ ε) (hx : x ∈ Ioo 0 ε) :
    (rightLarge F ε x → Slow F x) ∧ (¬rightLarge F ε x → Slow (rev F) x) := by
  by_cases hz : x ∈ zone F ε
  · constructor
    · exact fun e ↦ e x (by simpa using hz)
    · intro e
      by_contra n
      exact e fun _ sub ↦ (compatible h sub).resolve_right n
  · exact ⟨fun _ ↦ (off_zone hx hz).1, fun _ ↦ (off_zone hx hz).2⟩

omit [NeZero p] [NeZero q] in
theorem rightLarge.local_const (h : Tail F δ ε) (hx : x ∈ zone F ε) :
    ∀ᶠ z in 𝓝 x, rightLarge F ε z ↔ rightLarge F ε x := by
  obtain ⟨a, b, e, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (zone_nhds h hx)
  have transfer {v w : ℝ} (hv : v ∈ Ioo a b) (hw : w ∈ Ioo a b) :
      rightLarge F ε v → rightLarge F ε w := by
    intro r y hy
    exact r y (uIcc_subset_uIcc_union_uIcc.trans
      (union_subset ((ordConnected_Ioo.uIcc_subset hv hw).trans sub) hy))
  filter_upwards [isOpen_Ioo.mem_nhds e] with z hz
  exact ⟨transfer hz e, transfer e hz⟩

end Submersion.Factorization.Lift
