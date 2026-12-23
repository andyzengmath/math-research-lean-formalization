import Hopf.FlatPlane

/-!
# Second derivative of the Cheeger curvature energy

At a common zero of the three area vectors, the quadratic term only involves
their velocities and the values of the smooth coefficients.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

private structure QuadraticAt (f : ℝ → ℝ) (q : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  zero : f 0 = 0
  first : deriv f 0 = 0
  second : iteratedDeriv 2 f 0 = 2 * q

private theorem QuadraticAt.add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : QuadraticAt f a) (hg : QuadraticAt g b) :
    QuadraticAt (fun s ↦ f s + g s) (a + b) := by
  refine ⟨hf.smooth.add hg.smooth, by simp [hf.zero, hg.zero], ?_, ?_⟩
  · rw [deriv_fun_add (hf.smooth.differentiableAt (by simp))
      (hg.smooth.differentiableAt (by simp)), hf.first, hg.first, zero_add]
  · rw [iteratedDeriv_fun_add hf.smooth hg.smooth, hf.second, hg.second, mul_add]

private theorem second_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun s ↦ f s * g s) 0 = f 0 * iteratedDeriv 2 g 0 +
      2 * deriv f 0 * deriv g 0 + iteratedDeriv 2 f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp [Finset.sum_range_succ, Nat.choose]

private theorem QuadraticAt.weight {f k : ℝ → ℝ} {a : ℝ}
    (hf : QuadraticAt f a) (hk : ContDiffAt ℝ 2 k 0) :
    QuadraticAt (fun s ↦ k s * f s) (k 0 * a) := by
  refine ⟨hk.mul hf.smooth, by simp [hf.zero], ?_, ?_⟩
  · rw [deriv_fun_mul (hk.differentiableAt (by simp))
      (hf.smooth.differentiableAt (by simp))]
    simp [hf.zero, hf.first]
  · rw [second_mul hk hf.smooth, hf.second, hf.zero, hf.first]
    ring

private theorem quadratic_product {f g : ℝ → ℝ} {v w : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (zf : f 0 = 0) (zg : g 0 = 0) (df : HasDerivAt f v 0) (dg : HasDerivAt g w 0) :
    QuadraticAt (fun s ↦ f s * g s) (v * w) := by
  refine ⟨hf.mul hg, by simp [zf], ?_, ?_⟩
  · simpa [zf, zg] using (df.fun_mul dg).deriv
  · rw [second_mul hf hg, zf, zg, df.deriv, dg.deriv]
    ring

private theorem quadratic_dot {a b : ℝ → Vec} {v w : Vec}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (za : a 0 = 0) (zb : b 0 = 0) (da : HasDerivAt a v 0) (db : HasDerivAt b w 0) :
    QuadraticAt (fun s ↦ dot (a s) (b s)) (dot v w) := by
  have coord (L : Vec →L[ℝ] ℝ) :
      QuadraticAt (fun s ↦ L (a s) * L (b s)) (L v * L w) :=
    quadratic_product (L.contDiff.contDiffAt.comp 0 ha) (L.contDiff.contDiffAt.comp 0 hb)
      (by simp [za]) (by simp [zb])
      (L.hasFDerivAt.comp_hasDerivAt 0 da) (L.hasFDerivAt.comp_hasDerivAt 0 db)
  let tail := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  exact ((coord (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).add
    (coord ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp tail))).add
    (coord ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp tail))

private theorem solve_smul (p : E) (t : ℝ) (w : Vec) :
    solve3 p (t • w) = t • solve3 p w := by
  change solve3 p (scale3 t w) = scale3 t (solve3 p w)
  simp only [solve3, dot_scale_right]
  ext <;> simp only [scale3, add3] <;> ring

/-- The input curves `w s` and `s • v` have the same first derivative at zero.
Homogeneity in the second argument computes the derivative along the latter curve. -/
private theorem solve_deriv {p : ℝ → E} {w : ℝ → Vec} {v : Vec}
    (hp : ContDiffAt ℝ ∞ p 0) (hd : denominator (p 0) ≠ 0)
    (zw : w 0 = 0) (dw : HasDerivAt w v 0) :
    HasDerivAt (fun s ↦ solve3 (p s) (w s)) (solve3 (p 0) v) 0 := by
  let S : ℝ × Vec → Vec := fun x ↦ solve3 (p x.1) x.2
  have proj₁ : ContDiffAt ℝ ∞ Prod.fst ((0 : ℝ), (0 : Vec)) := contDiffAt_fst
  have proj₂ : ContDiffAt ℝ ∞ Prod.snd ((0 : ℝ), (0 : Vec)) := contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ S (0, 0) :=
    smooth_solve3 (hp.comp (f := Prod.fst) (0, 0) proj₁) proj₂ hd
  let L := fderiv ℝ S ((0 : ℝ), (0 : Vec))
  have dS : HasFDerivAt S L (0, 0) := (hs.differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have pair_w : HasDerivAt (fun s ↦ (s, w s)) (1, v) 0 :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id (0 : ℝ)) dw
  have pair_l : HasDerivAt (fun s : ℝ ↦ (s, s • v)) (1, v) 0 :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id (0 : ℝ)) line
  have dSw : HasFDerivAt S L (0, w 0) := by simpa only [zw] using dS
  have dSl : HasFDerivAt S L (0, (0 : ℝ) • v) := by simpa only [zero_smul] using dS
  have actual : HasDerivAt (fun s ↦ solve3 (p s) (w s)) (L (1, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := S) (f := fun s ↦ (s, w s)) 0 dSw pair_w
  have linearized : HasDerivAt (fun s : ℝ ↦ solve3 (p s) (s • v)) (L (1, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := S) (f := fun s : ℝ ↦ (s, s • v)) 0 dSl pair_l
  have fixed_v := (smooth_solve3 hp (a := fun _ ↦ v) contDiffAt_const hd).differentiableAt
    (by simp)
  have tangent : HasDerivAt (fun s : ℝ ↦ solve3 (p s) (s • v)) (solve3 (p 0) v) 0 := by
    simpa [solve_smul] using (hasDerivAt_id (0 : ℝ)).fun_smul fixed_v.hasDerivAt
  exact linearized.unique tangent ▸ actual

/-- At a zero of all three area curves, the transverse second derivative is
twice the weighted energy of their velocities at the common base point. -/
theorem energy_second (p : ℝ → E) (a b c : ℝ → Vec) (k : ℝ → ℝ)
    (hp : ContDiffAt ℝ ∞ p 0) (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (hc : ContDiffAt ℝ ∞ c 0) (hk : ContDiffAt ℝ ∞ k 0)
    (hd : denominator (p 0) ≠ 0) (za : a 0 = 0) (zb : b 0 = 0) (zc : c 0 = 0) :
    let f := fun s ↦ k s * energy (p s) (a s) (b s) (c s)
    deriv f 0 = 0 ∧ deriv (deriv f) 0 =
      2 * k 0 * energy (p 0) (deriv a 0) (deriv b 0) (deriv c 0) := by
  have le₂ : (2 : ℕ∞ω) ≤ ∞ := by simp
  have da := (ha.differentiableAt (by simp)).hasDerivAt
  have db := (hb.differentiableAt (by simp)).hasDerivAt
  have dc := (hc.differentiableAt (by simp)).hasDerivAt
  let w := fun s ↦ a s + b s + c s
  have hw : ContDiffAt ℝ ∞ w 0 := (ha.add hb).add hc
  have zw : w 0 = 0 := by simp [w, za, zb, zc]
  have dw := (da.fun_add db).fun_add dc
  have zs : solve3 (p 0) (w 0) = 0 := by
    simpa only [zero_smul, zw] using solve_smul (p 0) 0 (0 : Vec)
  have ds := solve_deriv hp hd zw dw
  have qa := quadratic_dot (ha.of_le le₂) (ha.of_le le₂) za za da da
  have qb := quadratic_dot (hb.of_le le₂) (hb.of_le le₂) zb zb db db
  have qc := quadratic_dot (hc.of_le le₂) (hc.of_le le₂) zc zc dc dc
  have qv := quadratic_dot (hw.of_le le₂) ((smooth_solve3 hp hw hd).of_le le₂) zw zs dw ds
  have areas := (qa.add qb).add (qc.weight (k := fun _ ↦ 1/2) contDiffAt_const)
  have correction := qv.weight (k := fun _ ↦ 3) contDiffAt_const
  have total : QuadraticAt (fun s ↦ k s * energy (p s) (a s) (b s) (c s))
      (k 0 * energy (p 0) (deriv a 0) (deriv b 0) (deriv c 0)) :=
    (areas.add correction).weight (hk.of_le le₂)
  refine ⟨total.first, ?_⟩
  have second (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [second, mul_assoc] using total.second

end Hopf.Ambient.Cheeger
