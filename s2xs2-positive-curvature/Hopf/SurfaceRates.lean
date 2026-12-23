import Hopf.SurfaceDiff
import Hopf.Connection

/-!
# Differentiating a family of angular surfaces

Joint regularity allows the parameter derivatives to commute with angular derivatives.
The resulting identities only require regularity at the point where they are evaluated.
-/

noncomputable section

open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Surface

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem d_eventually {f g : X → Y} {z : X} (he : f =ᶠ[𝓝 z] g) (a : X) :
    d a f z = d a g z := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) a

section Mixed

variable {F : Param → Param → Y} {p x : Param} {n m : ℕ∞ω}

private theorem right_reg (hf : ContDiffAt ℝ n (Function.uncurry F) (p,x)) (h : m + 1 ≤ n)
    (u : Param) :
    ContDiffAt ℝ m (fun z : Param × Param ↦ d u (F z.1) z.2) (p,x) := by
  let f (z : Param × Param) (y : Param) := F z.1 y
  have hh : ContDiffAt ℝ n (Function.uncurry f) ((p,x),x) :=
    hf.comp ((p,x),x) (f := fun z : (Param × Param) × Param ↦ (z.1.1,z.2)) (by fun_prop)
  exact (hh.fderiv (g := Prod.snd) contDiffAt_snd h).clm_apply contDiffAt_const

private theorem left_reg (hf : ContDiffAt ℝ n (Function.uncurry F) (p,x)) (h : m + 1 ≤ n)
    (a : Param) :
    ContDiffAt ℝ m (fun z : Param × Param ↦ d a (fun q ↦ F q z.2) z.1) (p,x) := by
  let f (z : Param × Param) (q : Param) := F q z.2
  have hh : ContDiffAt ℝ n (Function.uncurry f) ((p,x),p) :=
    hf.comp ((p,x),p) (f := fun z : (Param × Param) × Param ↦ (z.2,z.1.2)) (by fun_prop)
  exact (hh.fderiv (g := Prod.fst) contDiffAt_fst h).clm_apply contDiffAt_const

theorem smooth_d_right (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (u : Param) :
    ContDiffAt ℝ ∞ (fun z : Param × Param ↦ d u (F z.1) z.2) (p,x) :=
  right_reg hf (by simp) u

theorem smooth_d_left (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a : Param) :
    ContDiffAt ℝ ∞ (fun z : Param × Param ↦ d a (fun q ↦ F q z.2) z.1) (p,x) :=
  left_reg hf (by simp) a

theorem smooth_dd_right (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (u v : Param) :
    ContDiffAt ℝ ∞ (fun z : Param × Param ↦ d u (d v (F z.1)) z.2) (p,x) :=
  smooth_d_right (F := fun q y ↦ d v (F q) y) (smooth_d_right hf v) u

theorem smooth_dd_left (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a b : Param) :
    ContDiffAt ℝ ∞ (fun z : Param × Param ↦ d a (d b (fun q ↦ F q z.2)) z.1) (p,x) :=
  smooth_d_left (F := fun q y ↦ d b (fun s ↦ F s y) q) (smooth_d_left hf b) a

private theorem slice_left {G : Param × Param → Y} (h : DifferentiableAt ℝ G (p,x))
    (a : Param) : d a (fun q ↦ G (q,x)) p = d (a,0) G (p,x) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p x)).fderiv a

private theorem slice_right {G : Param × Param → Y} (h : DifferentiableAt ℝ G (p,x))
    (u : Param) : d u (fun y ↦ G (p,y)) x = d (0,u) G (p,x) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv u

private theorem twice_at {f : X → Y} {z : X} (hf : ContDiffAt ℝ 2 f z) (a b : X) :
    d a (d b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have r := hd.differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  exact (DFunLike.congr_fun r.fderiv a).trans (by simp)

private theorem swap_two (hf : ContDiffAt ℝ 2 (Function.uncurry F) (p,x)) (a u : Param) :
    d a (fun q ↦ d u (F q) x) p = d u (fun y ↦ d a (fun q ↦ F q y) p) x := by
  let G := Function.uncurry F
  have near : ∀ᶠ z in 𝓝 (p,x), DifferentiableAt ℝ G z :=
    ((hf.of_le (m := 1) (by norm_num)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt_one
  have nearL : ContinuousAt (fun q : Param ↦ (q,x)) p := continuousAt_id.prodMk continuousAt_const
  have nearR : ContinuousAt (fun y : Param ↦ (p,y)) x := continuousAt_const.prodMk continuousAt_id
  have hL : (fun q ↦ d u (F q) x) =ᶠ[𝓝 p] fun q ↦ d (0,u) G (q,x) :=
    (nearL.eventually near).mono fun _ h ↦ slice_right h u
  have hR : (fun y ↦ d a (fun q ↦ F q y) p) =ᶠ[𝓝 x] fun y ↦ d (a,0) G (p,y) :=
    (nearR.eventually near).mono fun _ h ↦ slice_left h a
  have reg (w : Param × Param) : DifferentiableAt ℝ (d w G) (p,x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  rw [d_eventually hL, d_eventually hR, slice_left (reg (0,u)), slice_right (reg (a,0)),
    twice_at hf, twice_at hf]
  exact hf.isSymmSndFDerivAt (by norm_num) (a,0) (0,u)

theorem d_swap (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a u : Param) :
    d a (fun q ↦ d u (F q) x) p = d u (fun y ↦ d a (fun q ↦ F q y) p) x :=
  swap_two (hf.of_le (by simp)) a u

private theorem swap_three (hf : ContDiffAt ℝ 3 (Function.uncurry F) (p,x)) (a u v : Param) :
    d a (fun q ↦ d u (d v (F q)) x) p = d u (d v (fun y ↦ d a (fun q ↦ F q y) p)) x := by
  have h : ContinuousAt (fun y : Param ↦ (p,y)) x := continuousAt_const.prodMk continuousAt_id
  have near := (hf.of_le (m := 2) (by norm_num)).eventually (by simp)
  calc
    _ = d u (fun y ↦ d a (fun q ↦ d v (F q) y) p) x :=
      swap_two (F := fun q y ↦ d v (F q) y) (right_reg hf (by norm_num) v) a u
    _ = _ := d_eventually ((h.eventually near).mono fun _ hy ↦ swap_two hy a v) u

theorem d_dd_swap (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a u v : Param) :
    d a (fun q ↦ d u (d v (F q)) x) p = d u (d v (fun y ↦ d a (fun q ↦ F q y) p)) x :=
  swap_three (hf.of_le (by simp)) a u v

theorem dd_d_swap (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a b u : Param) :
    d a (d b (fun q ↦ d u (F q) x)) p = d u (fun y ↦ d a (d b (fun q ↦ F q y)) p) x := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun y q ↦ F q y) (x,p) :=
    hf.comp (x,p) (f := fun z : Param × Param ↦ (z.2,z.1)) (by fun_prop)
  exact (d_dd_swap h u a b).symm

theorem dd_swap (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (a b u v : Param) :
    d a (d b (fun q ↦ d u (d v (F q)) x)) p =
      d u (d v (fun y ↦ d a (d b (fun q ↦ F q y)) p)) x := by
  have h : ContinuousAt (fun q : Param ↦ (q,x)) p := continuousAt_id.prodMk continuousAt_const
  have near := (hf.of_le (m := 3) (by simp)).eventually (by simp)
  calc
    _ = d a (fun q ↦ d u (d v (fun y ↦ d b (fun s ↦ F s y) q)) x) p :=
      d_eventually ((h.eventually near).mono fun _ hq ↦ swap_three hq b u v) a
    _ = _ := d_dd_swap (F := fun q y ↦ d b (fun s ↦ F s y) q) (smooth_d_left hf b) a u v

end Mixed

section Products

variable {p : Param}

private theorem differentiable_near {f : X → Y} {z : X} (hf : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt_one

private theorem apply_rule {c : Param → Y →L[ℝ] Z} {w : Param → Y}
    (hc : DifferentiableAt ℝ c p) (hw : DifferentiableAt ℝ w p) (a : Param) :
    d a (fun q ↦ c q (w q)) p = c p (d a w p) + d a c p (w p) := by
  exact DFunLike.congr_fun (hc.hasFDerivAt.clm_apply hw.hasFDerivAt).fderiv a

private theorem sum_rule {f g : Param → Y}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : Param) :
    d a (fun q ↦ f q + g q) p = d a f p + d a g p :=
  DFunLike.congr_fun (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv a

private theorem dd_apply_zero {c : Param → Y →L[ℝ] Z} {w : Param → Y}
    (hc : ContDiffAt ℝ ∞ c p) (hw : ContDiffAt ℝ ∞ w p) (hc₀ : c p = 0) (hw₀ : w p = 0)
    (a b : Param) : d a (d b (fun q ↦ c q (w q))) p =
      d a c p (d b w p) + d b c p (d a w p) := by
  have he : d b (fun q ↦ c q (w q)) =ᶠ[𝓝 p]
      fun q ↦ c q (d b w q) + d b c q (w q) := by
    filter_upwards [differentiable_near hc, differentiable_near hw] with q hq kq
    exact apply_rule hq kq b
  have hc' := hc.differentiableAt (by simp)
  have hw' := hw.differentiableAt (by simp)
  have hdw := (smooth_d hw b).differentiableAt (by simp)
  have hdc := (smooth_d hc b).differentiableAt (by simp)
  rw [d_eventually he, sum_rule (hc'.clm_apply hdw) (hdc.clm_apply hw'),
    apply_rule hc' hdw, apply_rule hdc hw', hc₀, hw₀]
  simp

/-- Both vector fields vanish at the center, so only the two cross terms survive. -/
theorem dd_pair_zero {A : Param → Form} {U V : Param → E}
    (hA : ContDiffAt ℝ ∞ A p) (hU : ContDiffAt ℝ ∞ U p) (hV : ContDiffAt ℝ ∞ V p)
    (hU₀ : U p = 0) (hV₀ : V p = 0) (a b : Param) :
    d a (d b (fun q ↦ A q (U q) (V q))) p =
      A p (d a U p) (d b V p) + A p (d b U p) (d a V p) := by
  have zero : A p (U p) = 0 := by simp [hU₀]
  rw [dd_apply_zero (hA.clm_apply hU) hV zero hV₀,
    apply_rule (hA.differentiableAt (by simp)) (hU.differentiableAt (by simp)),
    apply_rule (hA.differentiableAt (by simp)) (hU.differentiableAt (by simp)), hU₀]
  simp

private theorem mul_rule {f g : Param → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : Param) :
    d a (fun q ↦ f q * g q) p = f p * d a g p + g p * d a f p :=
  DFunLike.congr_fun (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv a

/-- At a critical zero of the numerator, the second derivative only divides by the value
of the denominator. -/
theorem dd_div_zero {f g : Param → ℝ}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (a b : Param) (hf₀ : f p = 0)
    (ha : d a f p = 0) (hb : d b f p = 0) (hg₀ : g p ≠ 0) :
    d a (d b (fun q ↦ f q / g q)) p = d a (d b f) p / g p := by
  let h := fun q ↦ (g q)⁻¹
  have hh : ContDiffAt ℝ ∞ h p := hg.inv hg₀
  have he : d b (fun q ↦ f q * h q) =ᶠ[𝓝 p]
      fun q ↦ f q * d b h q + h q * d b f q := by
    filter_upwards [differentiable_near hf, differentiable_near hh] with q hq kq
    exact mul_rule hq kq b
  have hf' := hf.differentiableAt (by simp)
  have hh' := hh.differentiableAt (by simp)
  have hdf := (smooth_d hf b).differentiableAt (by simp)
  have hdh := (smooth_d hh b).differentiableAt (by simp)
  simp only [div_eq_mul_inv]
  change d a (d b (fun q ↦ f q * h q)) p = d a (d b f) p * h p
  rw [d_eventually he, sum_rule (hf'.fun_mul hdh) (hh'.fun_mul hdf),
    mul_rule hf' hdh, mul_rule hh' hdf, hf₀, ha, hb]
  ring

end Products

end Hopf.Ambient.Surface
