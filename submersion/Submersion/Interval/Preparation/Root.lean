module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A continuous perturbation of a complex monomial has a nearby root

Along a radial homotopy of nonvanishing boundary maps, the quotient
between the endpoints has a continuous logarithm. A positive power of
the coordinate has no such logarithm. Holomorphicity is unnecessary.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex

namespace Submersion.Interval.Local.Preparation

variable {r : ℝ} {k : ℕ} {f g h : ℂ → ℂ}

def LogRatio (r : ℝ) (f g : ℂ → ℂ) : Prop :=
  ∃ u : ℂ → ℂ, ContinuousOn u (sphere 0 r) ∧
    ∀ z ∈ sphere (0 : ℂ) r, f z = g z * exp (u z)

theorem LogRatio.symm (a : LogRatio r f g) : LogRatio r g f := by
  obtain ⟨u, c, eq⟩ := a
  refine ⟨fun z ↦ -u z, c.neg, fun z hz ↦ ?_⟩
  rw [eq z hz, exp_neg, mul_inv_cancel_right₀ (exp_ne_zero _)]

theorem LogRatio.trans (a : LogRatio r f g) (b : LogRatio r g h) : LogRatio r f h := by
  obtain ⟨u, c, e⟩ := a
  obtain ⟨v, d, w⟩ := b
  exact ⟨fun z ↦ v z + u z, d.add c, fun z hz ↦ by
    rw [e z hz, w z hz, exp_add, mul_assoc]⟩

theorem LogRatio.close (sf : ContinuousOn f (sphere 0 r)) (sg : ContinuousOn g (sphere 0 r))
    (near : ∀ z ∈ sphere (0 : ℂ) r, ‖f z - g z‖ < ‖g z‖) : LogRatio r f g := by
  have nz (z) (hz : z ∈ sphere (0 : ℂ) r) :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (near z hz))
  have slit (z) (hz : z ∈ sphere (0 : ℂ) r) : f z / g z ∈ slitPlane := by
    have lt : ‖(f z - g z) / g z‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (nz z hz))]
      exact near z hz
    have e := mem_slitPlane_of_norm_lt_one lt
    rwa [sub_div, div_self (nz z hz), add_sub_cancel] at e
  refine ⟨fun z ↦ log (f z / g z), (sf.div sg nz).clog slit, fun z hz ↦ ?_⟩
  rw [exp_log (slitPlane_ne_zero (slit z hz)), mul_div_cancel₀ _ (nz z hz)]

theorem radial_log (hr : 0 < r) (sf : ∀ z, ‖z‖ ≤ r → ContinuousAt f z)
    (nz : ∀ z, ‖z‖ ≤ r → f z ≠ 0) : LogRatio r f (fun _ ↦ 1) := by
  let F (t : ℝ) (z : ℂ) := f (t * z)
  have sub (t) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) :
      ‖(t : ℂ) * z‖ ≤ r := by
    rw [mem_sphere, dist_zero_right] at hz
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, hz]
    exact mul_le_of_le_one_left hr.le ht.2
  have c (t) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (F t) (sphere 0 r) := by
    intro z hz
    exact ((sf _ (sub t ht z hz)).comp (by fun_prop : ContinuousAt
      (fun w : ℂ ↦ (t : ℂ) * w) z)).continuousWithinAt
  have localStep (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, LogRatio r (F u) (F t) := by
    let U := {p : ℝ × ℂ | ‖F p.1 p.2 - F t p.2‖ < ‖F t p.2‖}
    have incl : {t} ×ˢ sphere (0 : ℂ) r ⊆ interior U := by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      change w = t at hw
      subst w
      have sm := sf _ (sub t ht z hz)
      have a : ContinuousAt (fun p : ℝ × ℂ ↦ F p.1 p.2) (t, z) :=
        sm.comp_of_eq (by fun_prop : ContinuousAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) (t, z)) rfl
      have b : ContinuousAt (fun p : ℝ × ℂ ↦ F t p.2) (t, z) :=
        sm.comp_of_eq (by fun_prop : ContinuousAt (fun p : ℝ × ℂ ↦ (t : ℂ) * p.2) (t, z)) rfl
      apply mem_interior_iff_mem_nhds.mpr
      apply (a.sub b).norm.eventually_lt b.norm
      simpa [F] using norm_pos_iff.mpr (nz _ (sub t ht z hz))
    obtain ⟨v, w, vo, _, tv, sw, good⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior incl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (vo.mem_nhds (tv (mem_singleton t)))] with u hu uv
    exact LogRatio.close (c u hu) (c t ht) fun z hz ↦
      interior_subset (good (show (u, z) ∈ v ×ˢ w from ⟨uv, sw hz⟩))
  have p : LogRatio r (F 1) (F 0) :=
    isPreconnected_Icc.induction₂ (fun v w ↦ LogRatio r (F w) (F v)) localStep
      (fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁) (fun _ _ _ _ h ↦ h.symm)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have eq : LogRatio r f (fun _ ↦ f 0) := by simpa [F] using p
  exact eq.trans ⟨fun _ ↦ log (f 0), continuousOn_const, fun _ _ ↦ by
    rw [exp_log (nz _ (by simpa using hr.le)), one_mul]⟩

theorem fixed_exp {u : ℝ → ℂ} (su : Continuous u)
    (e : ∀ t, exp (u t) = exp (u 0)) (a : ℝ) : u a = u 0 := by
  have loc (t : ℝ) : ∀ᶠ s in 𝓝[univ] t, u s = u t := by
    have c : ContinuousAt (fun s ↦ (u s - u t).im) t := by fun_prop
    have sm := c.eventually (Ioo_mem_nhds
      (show -Real.pi < (u t - u t).im by simpa using Real.pi_pos)
      (show (u t - u t).im < Real.pi by simpa using Real.pi_pos))
    filter_upwards [sm.filter_mono nhdsWithin_le_nhds] with s hs
    apply sub_eq_zero.mp
    rw [← log_exp hs.1 hs.2.le, exp_sub, e s, e t, div_self (exp_ne_zero _), log_one]
  exact isPreconnected_univ.induction₂ (fun x y ↦ u y = u x) (fun t _ ↦ loc t)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁) (fun _ _ _ _ h ↦ h.symm) (mem_univ 0) (mem_univ a)

theorem monomial_no_log (hr : 0 < r) (hk : 0 < k) (c : ℂ) :
    ¬ LogRatio r (fun z ↦ c * z ^ k) (fun _ ↦ 1) := by
  rintro ⟨u, su, e⟩
  let z (t : ℝ) := (r : ℂ) * exp (t * I)
  have circle (t) : z t ∈ sphere (0 : ℂ) r := by
    unfold z
    rw [mem_sphere, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      norm_exp_ofReal_mul_I, mul_one]
  have v : Continuous (u ∘ z) := su.comp_continuous (by unfold z; fun_prop) circle
  let w (t : ℝ) := u (z t) - (k : ℂ) * (t * I)
  have sw : Continuous w := v.sub (by fun_prop)
  have val (t) : exp (w t) = c * (r : ℂ)^k := by
    have a := e _ (circle t)
    simp only [one_mul] at a
    unfold w
    rw [exp_sub, exp_natCast_mul, ← a]
    unfold z
    rw [mul_pow, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero k (exp_ne_zero _))]
  have eq := fixed_exp sw (fun t ↦ (val t).trans (val 0).symm) (2 * Real.pi)
  simp only [w, z, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, ofReal_zero,
    zero_mul, exp_zero, mul_one, mul_zero, sub_zero, sub_eq_self] at eq
  have kp : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact (mul_ne_zero kp (mul_ne_zero
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)) eq

theorem perturbed_root (hr : 0 < r) (hk : 0 < k) (c : ℂ)
    (sf : ∀ z, ‖z‖ ≤ r → ContinuousAt f z)
    (close : ∀ z, ‖z‖ = r → ‖f z - c * z ^ k‖ < ‖c * z ^ k‖) :
    ∃ z, ‖z‖ ≤ r ∧ f z = 0 := by
  by_contra! nz
  have sf' : ContinuousOn f (sphere 0 r) := fun z hz ↦
    (sf z (by simpa [mem_sphere] using (sphere_subset_closedBall hz))).continuousWithinAt
  have eq := LogRatio.close sf' (by fun_prop : ContinuousOn
    (fun z : ℂ ↦ c * z ^ k) (sphere 0 r)) fun z hz ↦ close z (by simpa [mem_sphere] using hz)
  exact monomial_no_log hr hk c (eq.symm.trans (radial_log hr sf nz))

end Submersion.Interval.Local.Preparation
