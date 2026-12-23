import Hopf.LimitGauss

/-!
# Radial length comparison

Along any differentiable tangent path in exponential coordinates, an upper bound on
the squared speed of its image controls the increase in radial distance.
-/

noncomputable section
open Set

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem form_nonneg {g : Form} (hg : Positive g) (u : E) : 0 ≤ g u u := by
  by_cases h : u = 0
  · simp [h]
  · exact (hg u h).le

private theorem form_cauchy {g : Form} (hs : Symmetric g) (hg : Positive g) (u v : E) :
    (g u v) ^ 2 ≤ g u u * g v v := by
  have h : discrim (g u u) (2 * g u v) (g v v) ≤ 0 := by
    apply discrim_le_zero
    intro a
    have h := form_nonneg hg (a • u + v)
    simp [hs v u] at h
    linarith only [h]
  unfold discrim at h
  linarith only [h]

private theorem sqrt_increase {S B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ s, 0 ≤ S s) (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt S (2 * B s) s)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, (B s) ^ 2 ≤ S s * K) :
    Real.sqrt (S 1) ≤ Real.sqrt (S 0) + Real.sqrt K := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let R (s : ℝ) := Real.sqrt (S s + ε ^ 2)
  let D (s : ℝ) := (2 * B s) / (2 * R s)
  have hp (s : ℝ) : 0 < S s + ε ^ 2 := add_pos_of_nonneg_of_pos (hS _) (sq_pos_of_pos hε)
  have dR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt R (D s) s :=
    ((hd s hs).add_const (ε ^ 2)).sqrt (hp s).ne'
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope R D zero_lt_one
    (fun s hs ↦ (dR s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ dR s (Ioo_subset_Icc_self hs))
  have h : B c ≤ Real.sqrt K * R c := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt (hp c).le]
    exact (hB c (Ioo_subset_Icc_self hc)).trans (by nlinarith only [mul_nonneg hK (sq_nonneg ε)])
  have hD : D c ≤ Real.sqrt K := by
    apply (div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (hp c)))).2
    linarith only [h]
  have h₀ : R 0 ≤ Real.sqrt (S 0) + ε := by
    apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) hε.le)
    change (Real.sqrt (S 0 + ε ^ 2)) ^ 2 ≤ _
    rw [Real.sq_sqrt (hp 0).le]
    nlinarith only [Real.sq_sqrt (hS 0), mul_nonneg (Real.sqrt_nonneg (S 0)) hε.le]
  have h₁ : Real.sqrt (S 1) ≤ R 1 :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  simp only [sub_zero, div_one] at e
  linarith only [e, hD, h₀, h₁]

/-- A path of squared speed at most `K` increases radial distance by at most `√K`. -/
theorem radial_triangle {p : E} {t K : ℝ} (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hK : 0 ≤ K) {w : ℝ → E}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ w s)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, tangentAt p (w s) ∧ tangentAt p (deriv w s))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1,
      let v := fderiv ℝ (shoot t p) (w s) (deriv w s)
      metric t (shoot t p (w s)) v v ≤ K) :
    Real.sqrt (metric t p (w 1) (w 1)) ≤
      Real.sqrt (metric t p (w 0) (w 0)) + Real.sqrt K := by
  let S (s : ℝ) := metric t p (w s) (w s)
  let B (s : ℝ) := metric t p (w s) (deriv w s)
  have hS (s : ℝ) : 0 ≤ S s := form_nonneg (metric_pos ht p) _
  apply sqrt_increase (S := S) (B := B) hK hS
  · intro s hm
    have h := (hd s hm).hasDerivAt
    refine (((metric t p).hasFDerivAt.comp_hasDerivAt s h).clm_apply h).congr_deriv ?_
    rw [metric_symm ht p (deriv w s) (w s), two_mul]
    rfl
  · intro s hm
    let L := fderiv ℝ (shoot t p) (w s)
    let q := shoot t p (w s)
    obtain ⟨hu, hv⟩ := hw s hm
    have h := form_cauchy (metric_symm ht q) (metric_pos ht q) (L (w s)) (L (deriv w s))
    rw [shoot_gauss ht hp hu hv, shoot_gauss ht hp hu hu] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hs s hm) (hS s))

/-- Unit-time radial length comparison for a logarithm curve starting at the origin. -/
theorem radial_length {p : E} {t K : ℝ} (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hK : 0 ≤ K) {w : ℝ → E} (hw₀ : w 0 = 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ w s)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, tangentAt p (w s) ∧ tangentAt p (deriv w s))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1,
      let v := fderiv ℝ (shoot t p) (w s) (deriv w s)
      metric t (shoot t p (w s)) v v ≤ K) :
    metric t p (w 1) (w 1) ≤ K := by
  apply (Real.sqrt_le_sqrt_iff hK).mp
  simpa [hw₀] using radial_triangle ht hp hK hd hw hs

end Hopf.Ambient.Cheeger.Parametric.Comparison
