import Hopf.CoeffGaussData
import Hopf.SurfaceScalar

/-! # The mixed contribution to the second Gauss variation along the diagonal -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Surface

private theorem ray_second {f : Param → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    {γ : ℝ → Param} {v : Param} (hγ : ∀ t, HasDerivAt γ v t) (hz : γ 0 = 0) :
    deriv (deriv (fun t ↦ f (γ t))) 0 = d v (d v f) 0 := by
  have hfγ : ContDiffAt ℝ ∞ f (γ 0) := hz ▸ hf
  have he : deriv (fun t ↦ f (γ t)) =ᶠ[𝓝 0] fun t ↦ d v f (γ t) := by
    filter_upwards [(hγ 0).continuousAt.eventually (eventually_diff hfγ)] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  rw [he.deriv_eq]
  have hd := (smooth_d hfγ v).differentiableAt (by simp)
  calc
    _ = d v (d v f) (γ 0) := (hd.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).deriv
    _ = _ := congrArg (d v (d v f)) hz

/-- Subtracting the pure tilt ray leaves half the time Hessian and one mixed entry. -/
theorem diagonal_second_sub_tilt {f : Param → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    deriv (deriv (fun t : ℝ ↦ f (t,t))) 0 / 2 -
      deriv (deriv (fun t : ℝ ↦ f (0,t))) 0 / 2 = changeCoeff f := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s,s)) ((1,1) : Param) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_id' t)
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (0,s)) eV t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)
  have split : ((1,1) : Param) = eU + eV := by simp [eU, eV]
  have sym := hf.isSymmSndFDerivAt (by simp) eU eV
  rw [ray_second hf hd rfl, ray_second hf ht rfl, changeCoeff]
  simp only [d_d hf, split, map_add, _root_.add_apply, sym]
  ring

private theorem changeCoeff_congr {f g : Param → ℝ} (he : f =ᶠ[𝓝 0] g) :
    changeCoeff f = changeCoeff g := by
  simp only [changeCoeff, dd_congr he]

private theorem changeCoeff_add {f g : Param → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    changeCoeff (fun q ↦ f q + g q) = changeCoeff f + changeCoeff g := by
  simp only [changeCoeff, dd_add hf hg]
  ring

private theorem changeCoeff_sub {f g : Param → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    changeCoeff (fun q ↦ f q - g q) = changeCoeff f - changeCoeff g := by
  simp only [changeCoeff, dd_sub hf hg]
  ring

private theorem changeCoeff_scale {f : Param → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (k : ℝ) :
    changeCoeff (fun q ↦ k * f q) = k * changeCoeff f := by
  simp only [changeCoeff, dd_scale hf]
  ring

private theorem changeCoeff_angular {f : Param → Param → ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0,0)) (u v : Param) :
    changeCoeff (fun q ↦ d u (d v (f q)) 0) =
      d u (d v (fun y ↦ changeCoeff (fun q ↦ f q y))) 0 := by
  have sm (a b : Param) : ContDiffAt ℝ ∞ (fun y ↦ d a (d b (fun q ↦ f q y)) 0) 0 :=
    (smooth_dd_left hf a b).comp 0 (f := fun y : Param ↦ ((0 : Param),y)) (by fun_prop)
  unfold changeCoeff
  rw [dd_swap hf, dd_swap hf]
  simp only [div_eq_inv_mul]
  rw [dd_add (contDiffAt_const.mul (sm eU eU)) (sm eV eU), dd_scale (sm eU eU)]

variable {F D : Param → ℝ} {A : Param → Form} {B : Param → Param → Param → E}
  {I : Param → Param → Param → Param → ℝ}

private theorem angular_smooth (h : RayGauss F D A B I) (i j u v : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ d u (d v (I q i j)) 0) 0 :=
  (smooth_dd_right (F := fun q y ↦ I q i j y) (h.smoothI i j) u v).comp 0
    (f := fun q : Param ↦ (q,(0 : Param))) (by fun_prop)

private theorem curl_smooth (h : RayGauss F D A B I) :
    ContDiffAt ℝ ∞ (fun q ↦ curl eU eV (I q) 0) 0 :=
  ((angular_smooth h eU eU eV eV).add (angular_smooth h eV eV eU eU)).sub
    (contDiffAt_const.mul (angular_smooth h eU eV eU eV))

theorem RayGauss.changeCoeff_curl (h : RayGauss F D A B I) :
    changeCoeff (fun q ↦ curl eU eV (I q) 0) = changeCurl I := by
  have sm := angular_smooth h
  have swap (i j u v : Param) :=
    changeCoeff_angular (f := fun q y ↦ I q i j y) (h.smoothI i j) u v
  unfold changeCurl curl
  rw [changeCoeff_sub ((sm eU eU eV eV).add (sm eV eV eU eU))
    (contDiffAt_const.mul (sm eU eV eU eV)), changeCoeff_add (sm eU eU eV eV) (sm eV eV eU eU),
    changeCoeff_scale (sm eU eV eU eV), swap, swap, swap]

private theorem pair_smooth (h : RayGauss F D A B I) (i j k l : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ A q (B q i j) (B q k l)) 0 :=
  (h.smoothA.clm_apply (h.smoothB i j)).clm_apply (h.smoothB k l)

private theorem changeCoeff_pair (h : RayGauss F D A B I) (i j k l : Param) :
    changeCoeff (fun q ↦ A q (B q i j) (B q k l)) =
      A 0 (d eU (fun p ↦ B p i j) 0) (d eU (fun p ↦ B p k l) 0) +
      A 0 (d eV (fun p ↦ B p i j) 0) (d eU (fun p ↦ B p k l) 0) +
      A 0 (d eU (fun p ↦ B p i j) 0) (d eV (fun p ↦ B p k l) 0) := by
  simp only [changeCoeff, dd_pair_zero h.smoothA (h.smoothB i j) (h.smoothB k l)
    (h.zeroB i j) (h.zeroB k l)]
  ring

theorem RayGauss.changeCoeff_bend (h : RayGauss F D A B I) :
    changeCoeff (fun q ↦ bend (A q) (B q) eU eV) =
      changeBend (A 0) (fun i j ↦ d eU (fun p ↦ B p i j) 0)
        (fun i j ↦ d eV (fun p ↦ B p i j) 0) := by
  unfold bend changeBend
  rw [changeCoeff_sub (pair_smooth h eU eV eU eV) (pair_smooth h eU eU eV eV),
    changeCoeff_pair h, changeCoeff_pair h]
  rw [h.symm (d eV (fun p ↦ B p eU eV) 0) (d eU (fun p ↦ B p eU eV) 0),
    h.symm (d eV (fun p ↦ B p eU eU) 0) (d eU (fun p ↦ B p eV eV) 0)]
  ring

/-- The second Gauss coefficient on the diagonal equals the tilt coefficient plus
the curvature and acceleration variations that involve the time parameter. -/
theorem RayGauss.second (h : RayGauss F D A B I) :
    deriv (deriv (fun t : ℝ ↦ F (t,t))) 0 / 2 =
      deriv (deriv (fun t : ℝ ↦ F (0,t))) 0 / 2 +
        3 * (-changeCurl I / 2 +
          changeBend (A 0) (fun i j ↦ d eU (fun p ↦ B p i j) 0)
            (fun i j ↦ d eV (fun p ↦ B p i j) 0)) := by
  let C (q : Param) := curl eU eV (I q) 0
  let N (q : Param) := bend (A q) (B q) eU eV
  have hc : ContDiffAt ℝ ∞ C 0 := curl_smooth h
  have hn : ContDiffAt ℝ ∞ N 0 := (pair_smooth h eU eV eU eV).sub (pair_smooth h eU eU eV eV)
  have he : (fun q ↦ F q * D q) =ᶠ[𝓝 0] fun q ↦ (-1 / 2) * C q + N q := by
    filter_upwards [h.gauss] with q hq
    rw [hq]
    dsimp only [C, N]
    ring
  have hprod : changeCoeff (fun q ↦ F q * D q) = changeCoeff F / 3 := by
    simp only [changeCoeff, dd_mul h.smoothF h.smoothD, h.zero, h.time, h.tilt, h.area]
    ring
  have eq := changeCoeff_congr he
  rw [hprod, changeCoeff_add (contDiffAt_const.mul hc) hn, changeCoeff_scale hc,
    h.changeCoeff_curl, h.changeCoeff_bend] at eq
  linarith only [eq, diagonal_second_sub_tilt h.smoothF]

end Hopf.Ambient.Reduction.Auxiliary
