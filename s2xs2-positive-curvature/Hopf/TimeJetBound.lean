import Hopf.Analysis

/-! # Locally uniform bounds from vanishing time jets -/

namespace Hopf.Ambient.Deformation

open Filter
open scoped Topology ContDiff

private noncomputable def timeDeriv {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℝ → X → Y) (t : ℝ) (x : X) : Y :=
  deriv (fun s ↦ f s x) t

private theorem smooth_timeDeriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y} {z : ℝ × X}
    (h : ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) z) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ timeDeriv f p.1 p.2) z := by
  let H (w : ℝ × X) (s : ℝ) := f s w.2
  have hH : ContDiffAt ℝ ∞ (Function.uncurry H) (z, z.1) :=
    h.comp (z, z.1) (f := fun q : (ℝ × X) × ℝ ↦ (q.2, q.1.2)) (by fun_prop)
  have hd := hH.fderiv (g := fun w : ℝ × X ↦ w.1) (m := ∞) (by fun_prop) (by simp)
  exact hd.clm_apply (g := fun _ ↦ (1 : ℝ)) contDiffAt_const

private theorem slice_hasDerivAt {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y} {s : ℝ} {x : X}
    (hs : ContDiffAt ℝ 1 (fun p : ℝ × X ↦ f p.1 p.2) (s, x)) (L : Y →L[ℝ] ℝ) :
    HasDerivAt (fun t ↦ L (f t x)) (L (timeDeriv f s x)) s := by
  have hd : DifferentiableAt ℝ (fun t ↦ f t x) s :=
    (hs.comp s (f := fun t ↦ (t, x)) (by fun_prop)).differentiableAt_one
  exact L.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt

/-- A common local time-jet estimate for all real continuous linear functionals on the target. -/
theorem time_jet_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y} {a : X}
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) (0,a)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × X in 𝓝 (0,a), 0 < p.1 →
      ∀ L : Y →L[ℝ] ℝ, (∀ k : ℕ, k < n →
        iteratedDeriv k (fun t ↦ L (f t p.2)) 0 = 0) →
        |L (f p.1 p.2)| ≤ C * p.1^n * ‖L‖ := by
  induction n generalizing f with
  | zero =>
    let C := ‖f 0 a‖ + 1
    have hC : ‖f 0 a‖ < C := lt_add_of_pos_right _ zero_lt_one
    have near : ∀ᶠ p : ℝ × X in 𝓝 (0, a), ‖f p.1 p.2‖ < C :=
      hs.continuousAt.norm.eventually_lt continuousAt_const hC
    refine ⟨C, (norm_nonneg _).trans_lt hC, ?_⟩
    filter_upwards [near] with p hp
    intro _ L _
    simpa only [Real.norm_eq_abs, pow_zero, mul_one] using
      (L.le_opNorm_of_le hp.le).trans_eq (mul_comm ‖L‖ C)
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih (f := timeDeriv f) (smooth_timeDeriv hs)
    have h₁ := (hs.of_le (m := 1) (by simp)).eventually (by simp)
    obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp (h₁.and hb)
    refine ⟨C, hC, Metric.eventually_nhds_iff.mpr ⟨r, hr, ?_⟩⟩
    intro p hp ht L jets
    rw [Prod.dist_eq, max_lt_iff] at hp
    have htr : p.1 < r := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using hp.1
    have inside {s : ℝ} (hsr : dist s 0 < r) : dist (s, p.2) (0, a) < r := by
      simpa only [Prod.dist_eq, max_lt_iff] using And.intro hsr hp.2
    have segment {s : ℝ} (hc : s ∈ Set.Icc 0 p.1) : dist s 0 < r := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hc.1] using hc.2.trans_lt htr
    have chain {s : ℝ} (hsr : dist s 0 < r) :=
      slice_hasDerivAt (good (inside hsr)).1 L
    have germ : deriv (fun t ↦ L (f t p.2)) =ᶠ[𝓝 0] fun t ↦ L (timeDeriv f t p.2) :=
      Metric.eventually_nhds_iff.mpr ⟨r, hr, fun _ hsr ↦ (chain hsr).deriv⟩
    have shifted (k : ℕ) (hk : k < n) :
        iteratedDeriv k (fun t ↦ L (timeDeriv f t p.2)) 0 = 0 := by
      rw [← germ.iteratedDeriv_eq k, ← iteratedDeriv_succ']
      exact jets (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ L (f t p.2))
      (fun t ↦ L (timeDeriv f t p.2)) ht
      (fun t h ↦ (chain (segment h)).continuousAt.continuousWithinAt)
      (fun t h ↦ chain (segment (Set.Ioo_subset_Icc_self h)))
    have hzero : L (f 0 p.2) = 0 := by simpa only [iteratedDeriv_zero] using jets 0 n.zero_lt_succ
    simp only [hzero, sub_zero] at heq
    have hcBound := (good (inside (segment (Set.Ioo_subset_Icc_self hc)))).2 hc.1 L shifted
    have hpow := pow_le_pow_left₀ hc.1.le hc.2.le n
    calc
      |L (f p.1 p.2)| = |L (timeDeriv f c p.2)| * p.1 := by
        rw [← (eq_div_iff ht.ne').mp heq, abs_mul, abs_of_pos ht]
      _ ≤ C * c^n * ‖L‖ * p.1 := mul_le_mul_of_nonneg_right hcBound ht.le
      _ ≤ C * p.1^n * ‖L‖ * p.1 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (norm_nonneg L)) ht.le
      _ = C * p.1^(n + 1) * ‖L‖ := by rw [pow_succ]; ring

end Hopf.Ambient.Deformation
