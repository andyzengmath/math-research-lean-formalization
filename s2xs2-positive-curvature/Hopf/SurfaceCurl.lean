import Hopf.SurfaceGauss
import Hopf.SurfaceScalar

/-!
# Angular derivatives of the metric coefficients in moving coordinates

The offset is the displacement in the first angular coordinate from the base point.
Its first derivative is constant, and its square has a single nonzero Hessian entry.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Surface

def angularCurl (a b c : Param → ℝ) (x : Param) : ℝ :=
  d eV (d eV a) x + d eU (d eU c) x - 2 * d eU (d eV b) x

theorem curl_eq_angularCurl (F : Param → Param → Param → ℝ) (x : Param) :
    curl eU eV F x = angularCurl (F eU eU) (F eU eV) (F eV eV) x := rfl

def offset (x y : Param) : ℝ := y.1 - x.1

@[fun_prop]
theorem smooth_offset (x y : Param) : ContDiffAt ℝ ∞ (offset x) y := by
  unfold offset
  fun_prop

variable {x : Param} {f g : Param → ℝ}

private theorem first_half (hf : DifferentiableAt ℝ f x) (p : Param) :
    d p (fun y ↦ f y / 2) x = d p f x / 2 := by
  simpa only [div_eq_inv_mul] using d_scale hf (2 : ℝ)⁻¹ p

private theorem first_offset (u y p : Param) : d p (offset u) y = p.1 := by
  change fderiv ℝ (fun z : Param ↦ z.1 - u.1) y p = p.1
  rw [fderiv_sub_const, fderiv_fst]
  rfl

private theorem offset_product (hf : DifferentiableAt ℝ f x) (u p : Param) :
    d p (fun y ↦ offset u y * f y) x = p.1 * f x + offset u x * d p f x := by
  rw [d_mul ((smooth_offset u x).differentiableAt (by simp)) hf, first_offset]
  ring

private theorem second_offset_product (hf : ContDiffAt ℝ ∞ f x) (p q : Param) :
    d p (d q (fun y ↦ offset x y * f y)) x = q.1 * d p f x + p.1 * d q f x := by
  have eq := (eventually_diff hf).mono fun _ hy ↦ offset_product hy x q
  have hdf := (smooth_d hf q).differentiableAt (by simp)
  have hor := (smooth_offset x x).differentiableAt (by simp)
  have hf' := hf.differentiableAt (by simp)
  rw [d_congr eq p, d_add (hf'.const_mul _) (hor.fun_mul hdf),
    d_scale hf', offset_product hdf]
  simp [offset]

private theorem second_square_product (hf : ContDiffAt ℝ ∞ f x) (p q : Param) :
    d p (d q (fun y ↦ (offset x y) ^ 2 / 2 * f y)) x = p.1 * q.1 * f x := by
  have eq : (fun y ↦ (offset x y) ^ 2 / 2 * f y) =
      fun y ↦ offset x y * (offset x y * (2⁻¹ * f y)) := by
    funext y
    ring
  have h : ContDiffAt ℝ ∞ (fun y ↦ offset x y * (2⁻¹ * f y)) x := by fun_prop
  have half : DifferentiableAt ℝ (fun y ↦ 2⁻¹ * f y) x :=
    (hf.differentiableAt (by simp)).const_mul _
  rw [eq, second_offset_product h, offset_product half, offset_product half]
  simp only [offset, sub_self, zero_mul, add_zero]
  ring

theorem angularCurl_add {a b c r s w : Param → ℝ}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hr : ContDiffAt ℝ ∞ r x) (hs : ContDiffAt ℝ ∞ s x) (hw : ContDiffAt ℝ ∞ w x) :
    angularCurl (fun y ↦ a y + r y) (fun y ↦ b y + s y) (fun y ↦ c y + w y) x =
      angularCurl a b c x + angularCurl r s w x := by
  simp only [angularCurl, dd_add ha hr, dd_add hb hs, dd_add hc hw]
  ring

theorem angularCurl_scale {a b c : Param → ℝ} (t : ℝ)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x) :
    angularCurl (fun y ↦ t * a y) (fun y ↦ t * b y) (fun y ↦ t * c y) x =
      t * angularCurl a b c x := by
  simp only [angularCurl, dd_scale ha, dd_scale hb, dd_scale hc]
  ring

local macro "curl_regularity" : tactic =>
  `(tactic| first
    | fun_prop
    | exact ContDiffAt.differentiableAt (n := ∞) (by fun_prop) (by simp))

/-- Curl of the linear offset terms and the first shear corrections. -/
theorem angularCurl_first {l m b A B C X Y Z : Param → ℝ} (t : ℝ)
    (hl : ContDiffAt ℝ ∞ l x) (hm : ContDiffAt ℝ ∞ m x) (hb : ContDiffAt ℝ ∞ b x)
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) (hC : ContDiffAt ℝ ∞ C x)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x) (hZ : ContDiffAt ℝ ∞ Z x) :
    angularCurl
      (fun y ↦ -2 * t ^ 2 * X y - offset x y * (2 * d eU l y - 2 * A y) -
        2 * (d eU b y + l y))
      (fun y ↦ -2 * t ^ 2 * Y y - offset x y * (d eU m y + d eV l y - 2 * B y) -
        (d eV b y + m y))
      (fun y ↦ -2 * t ^ 2 * Z y - offset x y * (2 * d eV m y - 2 * C y)) x =
      -2 * t ^ 2 * angularCurl X Y Z x + 4 * (d eU C x - d eV B x) := by
  have trip : d eV (d eV (d eU b)) x = d eU (d eV (d eV b)) x := by
    rw [d_triple hb eV eV eU, d_comm (smooth_d hb eV) eV eU]
  simp (disch := curl_regularity) only [angularCurl, dd_sub, dd_scale,
    dd_add, second_offset_product, d_add, d_sub, d_scale,
    show eU.1 = 1 from rfl, show eV.1 = 0 from rfl, zero_mul, one_mul, add_zero, zero_add]
  rw [trip, d_comm hm eV eU]
  ring

/-- Curl of the quadratic offset terms. The first component's linear coefficient is free. -/
theorem angularCurl_second {R S m b Y Z C P V : Param → ℝ} (t : ℝ)
    (hR : ContDiffAt ℝ ∞ R x) (hS : ContDiffAt ℝ ∞ S x) (hm : ContDiffAt ℝ ∞ m x)
    (hb : ContDiffAt ℝ ∞ b x) (hY : ContDiffAt ℝ ∞ Y x) (hZ : ContDiffAt ℝ ∞ Z x)
    (hC : ContDiffAt ℝ ∞ C x) (hP : ContDiffAt ℝ ∞ P x) (hV : ContDiffAt ℝ ∞ V x) :
    angularCurl
      (fun y ↦ (offset x y) ^ 2 / 2 * R y + offset x y * P y + 2 * b y - t ^ 3 * V y)
      (fun y ↦ (offset x y) ^ 2 / 2 * S y +
        offset x y * (m y + 2 * (d eV b y / 2 + t ^ 2 * Y y)))
      (fun y ↦ (offset x y) ^ 2 / 2 * (2 * d eV m y - 2 * C y) +
        offset x y * (2 * t ^ 2 * Z y)) x =
      -2 * C x + 4 * t ^ 2 * (d eU Z x - d eV Y x) - t ^ 3 * d eV (d eV V) x := by
  simp (disch := curl_regularity) only [angularCurl, dd_sub, dd_add, dd_scale,
    second_offset_product, second_square_product, d_add, first_half, d_scale,
    show eU.1 = 1 from rfl, show eV.1 = 0 from rfl, zero_mul, one_mul, add_zero, zero_add, mul_zero]
  ring

end Hopf.Ambient.Surface
