import Hopf.CheegerHalf

/-!
# Uniform comparison of the limiting metrics

Compactness in the base point and the normalized ambient vector gives two-sided metric
bounds and uniform convergence of the two-parameter family at the origin.
-/

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Set Metric
open scoped ContDiff Topology

/-- Relative comparison of two quadratic forms on the tangent spaces. -/
def Near (G H : E → Form) (δ : ℝ) : Prop :=
  ∀ p : E, unitSphereProduct p → ∀ v : E, tangentAt p v →
    (1 - δ) * G p v v ≤ H p v v ∧ H p v v ≤ (1 + δ) * G p v v

private abbrev unitPairs : Set (E × E) :=
  {p : E | unitSphereProduct p} ×ˢ sphere (0 : E) 1

private theorem compact_unitPairs : IsCompact unitPairs :=
  compact_product.prod (isCompact_sphere _ _)

private theorem diag_of_unit (A : Form) {u : E} (hu : u ≠ 0) :
    A (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) * ‖u‖^2 = A u u := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hu]

/-- Uniform ambient coercivity and boundedness for one Cheeger parameter. -/
theorem metric_bounds {t : ℝ} (ht : 0 ≤ t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p : E, unitSphereProduct p → ∀ u : E,
      a * ‖u‖^2 ≤ metric t p u u ∧ metric t p u u ≤ b * ‖u‖^2 := by
  let f := fun z : E × E ↦ metric t z.1 z.2 z.2
  have hf : ContinuousOn f unitPairs := by
    intro z _
    have hm := smooth_metric (p := Prod.fst) (x := z) contDiffAt_const contDiffAt_fst ht
    exact ((hm.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).continuousAt.continuousWithinAt
  have hne : unitPairs.Nonempty := by
    refine ⟨((eA, eA), (eA, eA)), ?_, ?_⟩
    · norm_num [unitSphereProduct, dot, eA]
    · simp [Prod.norm_def, eA]
  have hpos (z : E × E) (hz : z ∈ unitPairs) : 0 < f z :=
    metric_pos ht z.1 z.2 (ne_of_mem_sphere hz.2 one_ne_zero)
  obtain ⟨x, hx, hmin⟩ := compact_unitPairs.exists_isMinOn hne hf
  obtain ⟨y, hy, hmax⟩ := compact_unitPairs.exists_isMaxOn hne hf
  refine ⟨f x, f y, hpos x hx, hpos y hy, ?_⟩
  intro p hp u
  by_cases hu : u = 0
  · subst u
    simp
  let w := ‖u‖⁻¹ • u
  have hw : (p, w) ∈ unitPairs :=
    ⟨hp, by simp [w, norm_smul, norm_ne_zero_iff.mpr hu]⟩
  have hlo := isMinOn_iff.mp hmin (p, w) hw
  have hhi := isMaxOn_iff.mp hmax (p, w) hw
  rw [← diag_of_unit (metric t p) hu]
  exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _),
    mul_le_mul_of_nonneg_right hhi (sq_nonneg _)⟩

/-- A uniform additive error on unit tangent vectors implies relative comparison. -/
theorem near_of_uniform {α t δ : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ H : E → Form,
      (∀ p : E, unitSphereProduct p → ∀ v : E, tangentAt p v → ‖v‖ = 1 →
        |H p v v - α * metric t p v v| < η) → Near (α • metric t) H δ := by
  obtain ⟨a, _, ha, _, hbound⟩ := metric_bounds ht
  refine ⟨δ * α * a, by positivity, ?_⟩
  intro H hH p hp v hv
  change (1 - δ) * (α * metric t p v v) ≤ H p v v ∧
    H p v v ≤ (1 + δ) * (α * metric t p v v)
  by_cases hzero : v = 0
  · subst v
    simp
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr hzero]
  have htan : tangentAt p w := by
    change tangentAt p (scale6 ‖v‖⁻¹ v)
    simp [tangentAt, scale6, dot_scale_right, hv.1, hv.2]
  have hlo : a ≤ metric t p w w := by simpa [hw] using (hbound p hp w).1
  have htol := mul_le_mul_of_nonneg_left hlo (mul_pos hδ hα).le
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (hH p hp w htan hw)
  have lo : (1 - δ) * (α * metric t p w w) ≤ H p w w := by linarith
  have hi : H p w w ≤ (1 + δ) * (α * metric t p w w) := by linarith
  rw [← diag_of_unit (metric t p) hzero, ← diag_of_unit (H p) hzero]
  simpa only [mul_assoc, w] using
    And.intro (mul_le_mul_of_nonneg_right lo (sq_nonneg ‖v‖))
      (mul_le_mul_of_nonneg_right hi (sq_nonneg ‖v‖))

private theorem diag_continuousAt (a : ℝ × ℝ) {p v : E} (hp : unitSphereProduct p) :
    ContinuousAt (fun z : (ℝ × ℝ) × E × E ↦ g z.1.1 z.1.2 z.2.1 z.2.2 z.2.2) (a, p, v) := by
  let dup (z : (ℝ × ℝ) × E × E) : (ℝ × ℝ) × E × E × E := (z.1, z.2.1, z.2.2, z.2.2)
  have hd : ContinuousAt dup (a, p, v) := by unfold dup; fun_prop
  exact (g_smooth_at a.1 a.2 p v v hp).continuousAt.comp (f := dup) (x := (a, p, v)) hd

private theorem eventually_close (f : (ℝ × ℝ) × E × E → ℝ)
    (hc : ∀ z ∈ unitPairs, ContinuousAt f ((0, 0), z)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 (0, 0), ∀ z ∈ unitPairs, |f (a, z) - f ((0, 0), z)| < η := by
  apply compact_unitPairs.eventually_forall_of_forall_eventually
  intro z hz
  let base (y : (ℝ × ℝ) × E × E) : (ℝ × ℝ) × E × E := ((0, 0), y.2)
  have hb : ContinuousAt base ((0, 0), z) := continuousAt_const.prodMk continuousAt_snd
  have hf := hc z hz
  have hbase := hf.comp (f := base) (x := ((0, 0), z)) hb
  exact (hf.sub hbase).abs.eventually_lt continuousAt_const (by
    change |f ((0, 0), z) - f ((0, 0), z)| < η
    simpa only [sub_self, abs_zero] using hη)

-- Keep the coordinate formula folded when comparing diagonal evaluations.
attribute [local irreducible] g

/-- One open parameter square gives the relative comparison on every tangent space. -/
theorem family_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ r : ℝ, |τ| < ε → |r| < ε →
      Near ((3/2 : ℝ) • metric (1/2)) (gForm τ r) δ := by
  obtain ⟨η, hη, hnear⟩ := near_of_uniform (by norm_num : 0 < (3/2 : ℝ))
    (by norm_num : 0 ≤ (1/2 : ℝ)) hδ
  let f := fun z : (ℝ × ℝ) × E × E ↦ g z.1.1 z.1.2 z.2.1 z.2.2 z.2.2
  have hf (z : E × E) (hz : z ∈ unitPairs) : ContinuousAt f ((0, 0), z) :=
    diag_continuousAt (p := z.1) (v := z.2) (0, 0) hz.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_close f hf hη)
  refine ⟨ε, hε, fun τ r hτ hr ↦ hnear (gForm τ r) ?_⟩
  intro p hp v _ hv
  have hd : dist (τ, r) (0, 0) < ε := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro hτ hr
  rw [gForm_apply, ← star_metric hp, ← g_origin]
  exact hball hd (p, v) ⟨hp, mem_sphere_zero_iff_norm.mpr hv⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
