import Hopf.Analysis

/-!
# Uniform Taylor estimates on compact parameter slices

For a smooth real scalar on two real parameters and an ambient normed space, the first-order
variation and the cubic Taylor remainder in the second parameter have common uniform bounds
near a compact zero-parameter slice.
-/

namespace Hopf

open Set Metric Filter
open scoped Topology ContDiff

private theorem abs_increment {f g : ℝ → ℝ} {C R : ℝ}
    (diff : ∀ s, |s| ≤ R → HasDerivAt f (g s) s)
    (bound : ∀ s, |s| ≤ R → |g s| ≤ C) (y : ℝ) (hy : |y| ≤ R) :
    |f y - f 0| ≤ C * |y| := by
  have mem (s : ℝ) : s ∈ closedBall (0 : ℝ) R ↔ |s| ≤ R := by
    simp [mem_closedBall]
  have est := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (diff s ((mem s).mp hs)).hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using bound s ((mem s).mp hs))
    ((mem 0).mpr (by simpa only [abs_zero] using (abs_nonneg y).trans hy)) ((mem y).mpr hy)
  simpa only [Real.norm_eq_abs, sub_zero] using est

private theorem taylor_on_ball (f : ℝ → ℝ) (r M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ s, |s| ≤ |r| → DifferentiableAt ℝ f s)
    (h₁ : ∀ s, |s| ≤ |r| → DifferentiableAt ℝ (deriv f) s)
    (h₂ : ∀ s, |s| ≤ |r| → DifferentiableAt ℝ (deriv (deriv f)) s)
    (b₁ : ∀ s, |s| ≤ |r| → |deriv f s| ≤ M)
    (b₃ : ∀ s, |s| ≤ |r| → |deriv (deriv (deriv f)) s| ≤ M) :
    |f r - f 0| ≤ M * |r| ∧
    |f r - (f 0 + r * deriv f 0 + r^2 * (deriv (deriv f) 0 / 2))| ≤ M * |r|^3 := by
  refine ⟨abs_increment (fun s hs ↦ (hf s hs).hasDerivAt) b₁ r le_rfl, ?_⟩
  let a := deriv f 0
  let b := deriv (deriv f) 0
  let e₁ (s : ℝ) := deriv f s - (a + s * b)
  let e₀ (s : ℝ) := f s - (f 0 + s * a + s^2 * (b / 2))
  have de₁ (s : ℝ) (hs : |s| ≤ |r|) :
      HasDerivAt e₁ (deriv (deriv f) s - b) s := by
    simpa [e₁] using (h₁ s hs).hasDerivAt.fun_sub
      ((hasDerivAt_const s a).fun_add ((hasDerivAt_id' s).mul_const b))
  have de₀ (s : ℝ) (hs : |s| ≤ |r|) : HasDerivAt e₀ (e₁ s) s := by
    have d := (hf s hs).hasDerivAt.fun_sub (((hasDerivAt_const s (f 0)).fun_add
      ((hasDerivAt_id' s).mul_const a)).fun_add
      (((hasDerivAt_id' s).fun_pow 2).mul_const (b / 2)))
    convert d using 1
    simp [e₁]
    ring
  have bound₂ (s : ℝ) (hs : |s| ≤ |r|) : |deriv (deriv f) s - b| ≤ M * |r| :=
    (abs_increment (fun u hu ↦ (h₂ u hu).hasDerivAt) b₃ s hs).trans
      (mul_le_mul_of_nonneg_left hs hM)
  have bound₁ (s : ℝ) (hs : |s| ≤ |r|) : |e₁ s| ≤ (M * |r|) * |r| := by
    have h := (abs_increment de₁ bound₂ s hs).trans
      (mul_le_mul_of_nonneg_left hs (mul_nonneg hM (abs_nonneg r)))
    have hz : e₁ 0 = 0 := by simp [e₁, a]
    simpa [hz] using h
  have h := abs_increment de₀ bound₁ r le_rfl
  have hz : e₀ 0 = 0 := by simp [e₀]
  simpa [hz, e₀, a, b, pow_succ, mul_assoc] using h

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial differentiation holds the first parameter and the spatial variable fixed. -/
noncomputable def rDeriv (G : (ℝ × ℝ) × X → ℝ) (z : (ℝ × ℝ) × X) : ℝ :=
  deriv (fun s ↦ G ((z.1.1, s), z.2)) z.1.2

theorem smooth_rDeriv {G : (ℝ × ℝ) × X → ℝ} {z : (ℝ × ℝ) × X}
    (h : ContDiffAt ℝ ∞ G z) : ContDiffAt ℝ ∞ (rDeriv G) z := by
  let H (w : (ℝ × ℝ) × X) (s : ℝ) := G ((w.1.1, s), w.2)
  have hH : ContDiffAt ℝ ∞ (Function.uncurry H) (z, z.1.2) :=
    h.comp (z, z.1.2)
      (f := fun q : ((ℝ × ℝ) × X) × ℝ ↦ ((q.1.1.1, q.2), q.1.2)) (by fun_prop)
  have hd := hH.fderiv (g := fun w : (ℝ × ℝ) × X ↦ w.1.2)
    (m := ∞) (by fun_prop) (by simp)
  exact hd.clm_apply (g := fun _ ↦ (1 : ℝ)) contDiffAt_const

private theorem diff_slice {G : (ℝ × ℝ) × X → ℝ} {z : (ℝ × ℝ) × X}
    (h : ContDiffAt ℝ 1 G z) : DifferentiableAt ℝ (fun s ↦ G ((z.1.1, s), z.2)) z.1.2 :=
  (h.comp z.1.2 (f := fun s ↦ ((z.1.1, s), z.2)) (by fun_prop)).differentiableAt_one

/-- Uniform linear variation and cubic remainder in the second real parameter. -/
theorem uniform_taylor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (hK : IsCompact K) (F : ℝ → ℝ → X → ℝ)
    (smooth : ∀ x ∈ K, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × X ↦ F z.1.1 z.1.2 z.2) ((0,0),x)) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ x ∈ K, ∀ t r : ℝ, |t| < δ → |r| < δ →
      let f := fun s ↦ F t s x
      |f r - f 0| ≤ M * |r| ∧
      |f r - (f 0 + r * deriv f 0 + r^2 * (deriv (deriv f) 0 / 2))| ≤ M * |r|^3 := by
  let G (z : (ℝ × ℝ) × X) := F z.1.1 z.1.2 z.2
  let D₁ := rDeriv G
  let D₂ := rDeriv D₁
  let D₃ := rDeriv D₂
  let B (z : (ℝ × ℝ) × X) := max |D₁ z| |D₃ z|
  have h₁ (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ D₁ ((0, 0), x) := smooth_rDeriv (smooth x hx)
  have h₂ (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ D₂ ((0, 0), x) := smooth_rDeriv (h₁ x hx)
  have hB (x) (hx : x ∈ K) : ContinuousAt B ((0, 0), x) :=
    (h₁ x hx).continuousAt.abs.max (smooth_rDeriv (h₂ x hx)).continuousAt.abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x ↦ B ((0, 0), x))
    (fun x hx ↦ ((hB x hx).comp <|
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt)
  let M := max 0 C + 1
  have hM : 0 < M := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have near (x) (hx : x ∈ K) : ∀ᶠ z in 𝓝 ((0, 0), x),
      ContDiffAt ℝ 1 G z ∧ ContDiffAt ℝ 1 D₁ z ∧ ContDiffAt ℝ 1 D₂ z ∧ B z < M := by
    have hxC : B ((0, 0), x) ≤ C := hC ⟨x, hx, rfl⟩
    have hlt : B ((0, 0), x) < M :=
      lt_add_of_le_of_pos (hxC.trans (le_max_right _ _)) zero_lt_one
    exact (((smooth x hx).of_le (m := 1) (by simp)).eventually (by simp)).and
      ((((h₁ x hx).of_le (m := 1) (by simp)).eventually (by simp)).and
        ((((h₂ x hx).of_le (m := 1) (by simp)).eventually (by simp)).and
          ((hB x hx).eventually_lt continuousAt_const hlt)))
  have uniform := hK.eventually_forall_of_forall_eventually (P := fun p x ↦
    ContDiffAt ℝ 1 G (p, x) ∧ ContDiffAt ℝ 1 D₁ (p, x) ∧
      ContDiffAt ℝ 1 D₂ (p, x) ∧ B (p, x) < M) near
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp uniform
  refine ⟨M, δ, hM, hδ, ?_⟩
  intro x hx t r ht hr
  have h (s : ℝ) (hs : |s| ≤ |r|) := hball (y := (t, s))
    (by simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using ⟨ht, hs.trans_lt hr⟩)
    x hx
  apply taylor_on_ball _ r M hM.le
  · exact fun s hs ↦ diff_slice (h s hs).1
  · exact fun s hs ↦ diff_slice (h s hs).2.1
  · exact fun s hs ↦ diff_slice (h s hs).2.2.1
  · exact fun s hs ↦ (le_max_left _ _).trans (h s hs).2.2.2.le
  · exact fun s hs ↦ (le_max_right _ _).trans (h s hs).2.2.2.le

end Hopf
