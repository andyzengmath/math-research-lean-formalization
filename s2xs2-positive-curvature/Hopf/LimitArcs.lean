import Hopf.EquatorDistance
import Hopf.Lift
import Hopf.LimitCalculus

/-!
# Uniformly bounded short arcs on a product of spheres
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem dot_scale (a : ℝ) (x y : Vec) : dot x (a • y) = a * dot x y :=
  dot_scale_right a x y

private theorem dot_scale_both (a : ℝ) (x : Vec) :
    dot (a • x) (a • x) = a ^ 2 * dot x x := by
  rw [dot_scale, dot_comm (a • x), dot_scale, sq, mul_assoc]

private theorem unit_perp (x : Vec) : ∃ v : Vec, dot v v = 1 ∧ dot x v = 0 := by
  let w : Vec := (-x.2.1, x.1, 0)
  by_cases h : w = 0
  · have hb := congrArg (fun z : Vec ↦ z.2.1) h
    exact ⟨(1, 0, 0), by norm_num [dot], by simpa [dot] using hb⟩
  · have hp : 0 < dot w w :=
      lt_of_le_of_ne (dot_self_nonneg w) (fun e ↦ h ((dot_zero_iff w).mp e.symm))
    refine ⟨(Real.sqrt (dot w w))⁻¹ • w, ?_, ?_⟩
    · rw [dot_scale_both, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · have hd : dot x w = 0 := by simp [w, dot]; ring
      rw [dot_scale, hd, mul_zero]

/-- Choose a unit tangent for the great-circle plane, also when the residual is zero. -/
private theorem arc_frame {x y : Vec} (hx : dot x x = 1) (hy : dot y y = 1) :
    ∃ θ : ℝ, ∃ v : Vec, 0 ≤ θ ∧ θ ≤ Real.pi ∧ Real.cos θ = dot x y ∧
      dot v v = 1 ∧ dot x v = 0 ∧ Real.cos θ • x + Real.sin θ • v = y := by
  let k := dot x y
  let w := y - k • x
  have hd : dot x w = 0 := calc
    dot x w = dot x y - k * dot x x := by simp [w, dot]; ring
    _ = 0 := by rw [hx]; simp [k]
  have hw : dot w w = 1 - k ^ 2 := calc
    dot w w = dot y y - 2 * k * dot x y + k ^ 2 * dot x x := by simp [w, dot]; ring
    _ = 1 - k ^ 2 := by rw [hx, hy]; dsimp [k]; ring
  have hk : |k| ≤ 1 := (sq_le_one_iff_abs_le_one k).mp (by linarith [dot_self_nonneg w])
  let θ := Real.arccos k
  have hc : Real.cos θ = k := Real.cos_arccos (abs_le.mp hk).1 (abs_le.mp hk).2
  have hs : dot w w = Real.sin θ ^ 2 := by
    rw [hw]
    linarith [show Real.sin θ ^ 2 + k ^ 2 = 1 by rw [← hc, Real.sin_sq_add_cos_sq]]
  have restore : k • x + w = y := add_sub_cancel _ _
  refine ⟨θ, ?_⟩
  by_cases h : Real.sin θ = 0
  · obtain ⟨v, hv, hperp⟩ := unit_perp x
    have hz : w = 0 := (dot_zero_iff w).mp (by simpa [h] using hs)
    exact ⟨v, Real.arccos_nonneg _, Real.arccos_le_pi _, hc, hv, hperp,
      by simpa [hc, h, hz] using restore⟩
  · refine ⟨(Real.sin θ)⁻¹ • w, Real.arccos_nonneg _, Real.arccos_le_pi _, hc, ?_, ?_, ?_⟩
    · rw [dot_scale_both, hs, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h)]
    · rw [dot_scale, hd, mul_zero]
    · rw [hc, smul_inv_smul₀ h, restore]

/-- The sine of the half angle controls the angle up to a uniform constant. -/
private theorem angle_bound {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    θ ≤ 8 * Real.sin (θ / 2) := by
  rcases eq_or_lt_of_le hθ with e | hp
  · simp [← e]
  have hq : 0 < θ / 4 := by positivity
  obtain ⟨a, ha, h⟩ := exists_deriv_eq_slope Real.sin hq Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn
  rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero] at h
  have hc : 1 / 2 ≤ Real.cos a := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi ha.1.le <;> linarith [ha.2, Real.pi_pos]
  have hl := mul_le_mul_of_nonneg_right hc hq.le
  rw [(eq_div_iff hq.ne').mp h] at hl
  have hm : Real.sin (θ / 4) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  linarith

private theorem dot_le_norm_sq (u : Vec) : dot u u ≤ 3 * ‖u‖ ^ 2 := by
  have ha := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le u)
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((norm_fst_le u.2).trans (norm_snd_le u))
  have hc := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((norm_snd_le u.2).trans (norm_snd_le u))
  simp only [Real.norm_eq_abs, sq_abs] at ha hb hc
  unfold dot
  nlinarith only [ha, hb, hc]

private theorem chord_bound {x y : Vec} (hx : dot x x = 1) (hy : dot y y = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi) (hc : Real.cos θ = dot x y) :
    θ ≤ 8 * dist x y := by
  have hd : dot (x - y) (x - y) = 2 - 2 * dot x y := calc
    _ = dot x x - 2 * dot x y + dot y y := by simp [dot]; ring
    _ = _ := by rw [hx, hy]; ring
  have hh := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, hc] at hh
  have he := dot_le_norm_sq (x - y)
  rw [hd] at he
  have hs : Real.sin (θ / 2) ≤ ‖x - y‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖x - y‖])
  rw [dist_eq_norm]
  linarith [angle_bound hθ hπ]

private theorem frame_sq {x v : Vec} (hx : dot x x = 1) (hv : dot v v = 1)
    (hp : dot x v = 0) (a b : ℝ) :
    dot (a • x + b • v) (a • x + b • v) = a ^ 2 + b ^ 2 := calc
  _ = a ^ 2 * dot x x + 2 * a * b * dot x v + b ^ 2 * dot v v := by simp [dot]; ring
  _ = _ := by rw [hx, hv, hp]; ring

private theorem factor_arc {x y : Vec} (hx : dot x x = 1) (hy : dot y y = 1) :
    ∃ c : ℝ → Vec, c 0 = x ∧ c 1 = y ∧ (∀ s, dot (c s) (c s) = 1) ∧
      Differentiable ℝ c ∧ ∀ s, ‖deriv c s‖ ≤ 8 * dist x y := by
  obtain ⟨θ, v, hθ, hπ, hc, hv, hp, hy'⟩ := arc_frame hx hy
  let c : ℝ → Vec := fun s ↦ Real.cos (s * θ) • x + Real.sin (s * θ) • v
  let d : ℝ → Vec := fun s ↦
    (-Real.sin (s * θ) * θ) • x + (Real.cos (s * θ) * θ) • v
  have hd (s : ℝ) : HasDerivAt c (d s) s := by
    have h : HasDerivAt (fun t : ℝ ↦ t * θ) θ s := by
      simpa using (hasDerivAt_id' s).mul_const θ
    exact (h.cos.smul_const x).add (h.sin.smul_const v)
  refine ⟨c, by simp [c], by simpa [c] using hy', ?_, fun s ↦ (hd s).differentiableAt, ?_⟩
  · intro s
    exact (frame_sq hx hv hp _ _).trans (Real.cos_sq_add_sin_sq _)
  · intro s
    rw [(hd s).deriv]
    apply le_trans _ (chord_bound hx hy hθ hπ hc)
    apply le_of_pow_le_pow_left₀ two_ne_zero hθ
    apply (Deformation.norm_sq_le_dot _).trans
    dsimp only [d]
    rw [frame_sq hx hv hp]
    nlinarith only [show (Real.sin (s * θ) ^ 2 + Real.cos (s * θ) ^ 2) * θ ^ 2 = θ ^ 2 by
      rw [Real.sin_sq_add_cos_sq, one_mul]]

/-- Great-circle arcs for the two sphere factors have a shared bound in the product norm. -/
theorem sphere_arcs :
    ∃ K : ℝ, 0 < K ∧ ∀ p q : E, unitSphereProduct p → unitSphereProduct q →
      ∃ c : ℝ → E, c 0 = p ∧ c 1 = q ∧ (∀ s, unitSphereProduct (c s)) ∧
        Differentiable ℝ c ∧ ∀ s, ‖deriv c s‖ ≤ K * dist p q := by
  refine ⟨8, by norm_num, ?_⟩
  intro p q hp hq
  obtain ⟨a, ha, ha', hua, hda, hsa⟩ := factor_arc hp.1 hq.1
  obtain ⟨b, hb, hb', hub, hdb, hsb⟩ := factor_arc hp.2 hq.2
  refine ⟨fun s ↦ (a s, b s), Prod.ext ha hb, Prod.ext ha' hb', fun s ↦ ⟨hua s, hub s⟩,
    hda.prodMk hdb, ?_⟩
  intro s
  have h : HasDerivAt (fun t ↦ (a t, b t)) (deriv a s, deriv b s) s :=
    HasFDerivAtFilter.prodMk (hda s).hasDerivAt (hdb s).hasDerivAt
  rw [h.deriv, Prod.norm_def, Prod.dist_eq]
  exact max_le ((hsa s).trans (by gcongr; exact le_max_left _ _))
    ((hsb s).trans (by gcongr; exact le_max_right _ _))

end Hopf.Ambient.Cheeger.Parametric.Comparison
