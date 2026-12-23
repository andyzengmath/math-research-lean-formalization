import Hopf.NormalPolynomial
import Hopf.SurfaceRates

/-!
# Scalar variations of a normalized plane polynomial
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Normal
open Surface

private theorem smooth_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (h : ContDiffAt ℝ ∞ F 0) (v : Param →L[ℝ] X) :
    ContDiffAt ℝ ∞ (F ∘ v) 0 :=
  (show ContDiffAt ℝ ∞ F (v 0) by simpa using h).comp 0 v.contDiff.contDiffAt

theorem mixed_polynomial {A B C : Motion → ℝ}
    (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0)
    (hc : ContDiffAt ℝ ∞ C 0) (a b : Change) :
    d a (d b (polynomial A B C)) 0 = d a.1 (d b.1 A) 0 +
      a.2 * d b.1 B 0 + b.2 * d a.1 B 0 + 2 * a.2 * b.2 * C 0 := by
  let v := combine a b
  let m := (ContinuousLinearMap.fst ℝ Motion ℝ).comp v
  let t := (ContinuousLinearMap.snd ℝ Motion ℝ).comp v
  have smA := smooth_slice ha m
  have smB := smooth_slice hb m
  have smC := smooth_slice hc m
  have ht : ContDiffAt ℝ ∞ (fun s ↦ t s) 0 := t.contDiff.contDiffAt
  have ht' := ht.differentiableAt (by simp)
  have dt (u : Param) : d u t = fun _ ↦ t u := by funext s; simp [d]
  have hs := mixed_slice (smooth_polynomial ha hb hc) v eU eV
  simp only [v, combine_u, combine_v] at hs
  rw [← hs]
  change d eU (d eV (fun s ↦ (A ∘ m) s + t s * (B ∘ m) s +
    t s ^ 2 * (C ∘ m) s)) 0 = _
  simp only [pow_two]
  rw [dd_add (smA.add (ht.mul smB)) ((ht.mul ht).mul smC), dd_add smA (ht.mul smB),
    dd_mul ht smB, dd_mul (ht.mul ht) smC, dd_mul ht ht]
  simp only [d_mul ht' ht', dt, map_zero, zero_mul, mul_zero, add_zero, zero_add]
  rw [mixed_slice ha, diff_slice hb, diff_slice hb]
  simp [d, m, t, v]
  ring

theorem first_normalized {P Q : Change → ℝ}
    (hp : ContDiffAt ℝ ∞ P 0) (hq : ContDiffAt ℝ ∞ Q 0)
    (zp : P 0 = 0) (dp : ∀ v, d v P 0 = 0) (zq : Q 0 = 9/8) (a : Change) :
    d a (fun s ↦ 2 * P s / Q s) 0 = 0 := by
  have nz : Q 0 ≠ 0 := by rw [zq]; norm_num
  have h := (((hp.differentiableAt (by simp)).hasFDerivAt.const_mul 2).mul
    ((hq.inv nz).differentiableAt (by simp)).hasFDerivAt)
  simp_rw [div_eq_mul_inv]
  have dz : fderiv ℝ P 0 a = 0 := dp a
  exact (DFunLike.congr_fun h.fderiv a).trans (by simp [zp, dz])

theorem mixed_normalized {P Q : Change → ℝ}
    (hp : ContDiffAt ℝ ∞ P 0) (hq : ContDiffAt ℝ ∞ Q 0)
    (zp : P 0 = 0) (dp : ∀ v, d v P 0 = 0) (zq : Q 0 = 9/8) (a b : Change) :
    d a (d b (fun s ↦ 2 * P s / Q s)) 0 = κ * d a (d b P) 0 := by
  let v := combine a b
  have nz : Q 0 ≠ 0 := by rw [zq]; norm_num
  have nz' : (Q ∘ v) 0 ≠ 0 := by simpa using nz
  have smP := smooth_slice hp v
  have smQ := smooth_slice hq v
  have critical (u : Param) : d u (P ∘ v) 0 = 0 := (diff_slice hp v u).trans (dp _)
  have sm : ContDiffAt ℝ ∞ (fun s ↦ 2 * P s / Q s) 0 :=
    (contDiffAt_const.mul hp).div hq nz
  have hs := mixed_slice sm v eU eV
  simp only [v, combine_u, combine_v] at hs
  rw [← hs]
  change d eU (d eV (fun s ↦ 2 * (P ∘ v) s / (Q ∘ v) s)) 0 = _
  simp_rw [mul_div_assoc]
  rw [dd_scale (f := fun s ↦ (P ∘ v) s / (Q ∘ v) s) (smP.div smQ nz'),
    dd_div_zero smP smQ eU eV (by simpa using zp)
    (critical eU) (critical eV) nz', mixed_slice hp]
  simp [v, zq, κ]
  ring

end Hopf.Ambient.Normal
