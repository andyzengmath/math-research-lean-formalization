import Hopf.Angular
import Hopf.ChartRegularity

/-!
# Angular derivatives of the chart metric

The tangent block is even separately in the two stereographic parameters. Each diagonal
entry is constant along the other parameter axis. Differentiating these restrictions gives
the four second derivatives appearing in the curvature numerator.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

private theorem angular_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} (hH : Differentiable ℝ H) (z w : E) (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ H (z + s • w)) (fderiv ℝ H (z + a • w) w) a := by
  have hl : HasDerivAt (fun s : ℝ ↦ z + s • w) w a := by
    simpa using ((hasDerivAt_id' a).smul_const w).const_add z
  exact (hH _).hasFDerivAt.comp_hasDerivAt a hl

private theorem angular_eval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → E →L[ℝ] F} {B : E →L[ℝ] F} {a : ℝ} (h : HasDerivAt H B a) (w : E) :
    HasDerivAt (fun s ↦ H s w) (B w) a := by
  simpa only [map_zero, add_zero] using h.clm_apply (hasDerivAt_const a w)

private theorem even_slope {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (he : ∀ s, f (-s) = f s) : d = 0 := by
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' 0).neg
  have hr : HasDerivAt f (-d) 0 := by
    simpa only [Function.comp_def, he, mul_neg, mul_one] using h.comp_of_eq 0 hn (by simp)
  linarith [h.unique hr]

attribute [local irreducible] chartMetric

private theorem angular_entries_congr (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) {a b c d : ℝ} (ha : a^2 = c^2) (hb : b^2 = d^2)
    {i j : E} (hi : i = Eu p ∨ i = Ev p) (hj : j = Eu p ∨ j = Ev p) :
    chartMetric t 0 p (a • Eu p + b • Ev p) i j =
      chartMetric t 0 p (c • Eu p + d • Ev p) i j := by
  obtain ⟨aa, ab, bb⟩ := angular_metric t p hp hs ht a b
  obtain ⟨cc, cd, dd⟩ := angular_metric t p hp hs ht c d
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [aa, cc, ha]
  · rw [ab, cd, ha, hb]
  · rw [chartMetric_symm t 0 p _ (Ev p) (Eu p), ab,
      chartMetric_symm t 0 p _ (Ev p) (Eu p), cd, ha, hb]
  · rw [bb, dd, hb]

/-- At every point of one angular axis the other angular derivative of each entry is zero. -/
private theorem angular_transverse (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (a : ℝ) (i j : E)
    (hi : i = Eu p ∨ i = Ev p) (hj : j = Eu p ∨ j = Ev p) :
    let C := fderiv ℝ (chartMetric t 0 p)
    C (a • Eu p) (Ev p) i j = 0 ∧ C (a • Ev p) (Eu p) i j = 0 := by
  have hd := (chartMetric_smooth t 0 hp).differentiable (by simp)
  have he (z w : E) :
      HasDerivAt (fun s : ℝ ↦ chartMetric t 0 p (z + s • w) i j)
        (fderiv ℝ (chartMetric t 0 p) z w i j) 0 := by
    simpa only [zero_smul, add_zero] using
      angular_eval (angular_eval (angular_line hd z w 0) i) j
  constructor
  · apply even_slope (he _ _)
    intro s
    exact angular_entries_congr t hp hs ht rfl (neg_sq s) hi hj
  · apply even_slope (he _ _)
    intro s
    simpa only [add_comm (a • Ev p)] using
      angular_entries_congr t hp hs ht (neg_sq s) (rfl : a^2 = a^2) hi hj

/-- All first metric derivatives with three angular frame arguments vanish at the center. -/
theorem angular_first (t : ℝ) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (u v w : E)
    (hu : u = Eu p ∨ u = Ev p) (hv : v = Eu p ∨ v = Ev p) (hw : w = Eu p ∨ w = Ev p) :
    fderiv ℝ (chartMetric t 0 p) 0 u v w = 0 := by
  have h := angular_transverse t hp hs ht 0 v w hv hw
  rcases hu with rfl | rfl
  · simpa only [zero_smul] using h.2
  · simpa only [zero_smul] using h.1

private theorem angular_const_entry {H : E → Form} (hH : Differentiable ℝ H) (w i : E)
    {c : ℝ} (hc : ∀ s : ℝ, H (s • w) i i = c) (a : ℝ) :
    fderiv ℝ H (a • w) w i i = 0 := by
  have hl := angular_eval (angular_eval (angular_line hH 0 w a) i) i
  simp only [zero_add, hc] at hl
  exact hl.unique (hasDerivAt_const a c)

private theorem angular_second_entry {C : E → MetricDerivative} (hd : Differentiable ℝ C)
    (u v i j : E) (he : ∀ s : ℝ, C (s • u) v i j = 0) :
    fderiv ℝ C 0 u v i j = 0 := by
  have hl := angular_eval (angular_eval (angular_eval (angular_line hd 0 u 0) v) i) j
  simp only [zero_add, zero_smul, he] at hl
  exact hl.unique (hasDerivAt_const 0 (0 : ℝ))

/-- The four angular Hessian entries in the curvature numerator vanish at the center. -/
theorem angular_second (t : ℝ) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    let D := fderiv ℝ (fderiv ℝ (chartMetric t 0 p)) 0
    let u := Eu p
    let v := Ev p
    D u v v u = 0 ∧ D v u u v = 0 ∧ D u u v v = 0 ∧ D v v u u = 0 := by
  have hH := chartMetric_smooth t 0 hp
  have hd : Differentiable ℝ (fderiv ℝ (chartMetric t 0 p)) :=
    (hH.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp)
  refine ⟨angular_second_entry hd _ _ _ _ (fun s ↦ ?_),
    angular_second_entry hd _ _ _ _ (fun s ↦ ?_),
    angular_second_entry hd _ _ _ _ (fun s ↦ ?_),
    angular_second_entry hd _ _ _ _ (fun s ↦ ?_)⟩
  · exact (angular_transverse t hp hs ht s _ _ (Or.inr rfl) (Or.inl rfl)).1
  · exact (angular_transverse t hp hs ht s _ _ (Or.inl rfl) (Or.inr rfl)).2
  · apply angular_const_entry (hH.differentiable (by simp)) _ _ (c := 9/8) _ s
    intro a
    simpa using (angular_metric t p hp hs ht a 0).2.2
  · apply angular_const_entry (hH.differentiable (by simp)) _ _ (c := 9/8) _ s
    intro b
    simpa using (angular_metric t p hp hs ht 0 b).1

end Hopf.Ambient
