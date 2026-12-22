module

public import GlobalResolutions.SmoothDivision
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# Smooth functions for the affine resolution

We work on the whole real plane, including the singular origin.
Restriction to the y-axis splits by pullback. Both division by x
on its kernel and the right inverse to ∂/∂x preserve joint smoothness.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

open Smooth

/-- The real algebra of globally smooth scalar functions. -/
def functions (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := show ContDiff ℝ ∞ (fun _ : E => c) from contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg

abbrev Plane := ℝ × ℝ
abbrev A := ↥(functions Plane)
abbrev Line := ↥(functions ℝ)

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : functions E) : ContDiff ℝ ∞ f.1 := f.property

def x : A := ⟨Prod.fst, show ContDiff ℝ ∞ (@Prod.fst ℝ ℝ) from contDiff_fst⟩
def y : A := ⟨Prod.snd, show ContDiff ℝ ∞ (@Prod.snd ℝ ℝ) from contDiff_snd⟩
def coordY : Line := ⟨id, show ContDiff ℝ ∞ (@id ℝ) from contDiff_id⟩

def axis : A →+* Line where
  toFun f := ⟨fun t => f.1 (0, t), (smooth f).comp (contDiff_const.prodMk contDiff_id)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def pull : Line →+* A where
  toFun f := ⟨fun p => f.1 p.2, (smooth f).comp contDiff_snd⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem axis_pull (f : Line) : axis (pull f) = f := rfl
@[simp] theorem axis_x : axis x = 0 := rfl
@[simp] theorem axis_y : axis y = coordY := rfl
@[simp] theorem pull_coordY : pull coordY = y := rfl

/-- On a ring with zero divisors the two cancellations below require
continuity across the coordinate hyperplane. -/
private theorem cancel_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, t * f t = t * g t) : f = g :=
  Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg fun t ht =>
    mul_left_cancel₀ (show t ≠ 0 from ht) (h t)

theorem x_injective : Function.Injective (fun f : A => x * f) := by
  intro f g h
  apply Subtype.ext
  funext p
  have eq : (fun t => f.1 (t, p.2)) = fun t => g.1 (t, p.2) :=
    cancel_continuous ((smooth f).continuous.comp (continuous_id.prodMk continuous_const))
      ((smooth g).continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => congrArg (fun a : A => a.1 (t, p.2)) h)
  exact congrFun eq p.1

theorem coordY_injective : Function.Injective (fun f : Line => coordY * f) := by
  intro f g h
  exact Subtype.ext (cancel_continuous (smooth f).continuous (smooth g).continuous
    (fun t => congrArg (fun a : Line => a.1 t) h))

/-- Differentiation along the first coordinate, as an actual real derivation. -/
def dx : Derivation ℝ A A where
  toFun f := ⟨fun p => fderiv ℝ f.1 p (1, 0), smooth_direction (smooth f) (1, 0)⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.1 + g.1) p (1, 0) = _
    rw [fderiv_add ((smooth f).differentiable (by simp) _)
      ((smooth g).differentiable (by simp) _)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.1) p (1, 0) = _
    rw [fderiv_const_smul ((smooth f).differentiable (by simp) _)]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (fun _ : Plane => (1 : ℝ)) p (1, 0) = 0
    rw [fderiv_const_apply]
    rfl
  leibniz' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.1 * g.1) p (1, 0) = _
    rw [fderiv_mul ((smooth f).differentiable (by simp) _)
      ((smooth g).differentiable (by simp) _)]
    rfl

@[simp] theorem dx_x : dx x = 1 := by
  apply Subtype.ext
  funext p
  change fderiv ℝ Prod.fst p (1, 0) = 1
  rw [fderiv_fst]
  rfl

theorem dx_apply (f : A) (p : Plane) :
    HasDerivAt (fun s => f.1 (s, p.2)) ((dx f).1 p) p.1 := by
  have h : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := by
    simpa [Prod.smul_mk, smul_eq_mul] using
      (((hasDerivAt_id' p.1).smul_const ((1, 0) : Plane)).const_add ((0, p.2) : Plane))
  exact ((smooth f).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 h

@[simp] theorem dx_pull (g : Line) : dx (pull g) = 0 := by
  apply Subtype.ext
  funext p
  exact (dx_apply (pull g) p).unique (hasDerivAt_const p.1 (g.1 p.2))

@[simp] theorem dx_y : dx y = 0 := dx_pull coordY

/-- The global divided difference or primitive integrand, without a case split at zero. -/
def averageX (g : A) : A :=
  ⟨fun p => mean g.1 (0, p.2) (p.1 • ((1, 0) : Plane)),
    smooth_mean (smooth g) (contDiff_const.prodMk contDiff_snd)
      (contDiff_fst.smul contDiff_const)⟩

theorem division (f : A) : f - pull (axis f) = x * averageX (dx f) := by
  apply Subtype.ext
  funext p
  have h := sub_eq_mul_mean (smooth f) (0, p.2) (1, 0) p.1
  rw [show ((0, p.2) : Plane) + p.1 • ((1, 0) : Plane) = p by
    ext <;> simp [smul_eq_mul]] at h
  exact h

theorem dx_eq_zero_iff (f : A) : dx f = 0 ↔ f = pull (axis f) := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    have hz : averageX 0 = 0 := by
      apply Subtype.ext
      funext p
      exact intervalIntegral.integral_zero
    rw [division, h, hz, mul_zero]
  · intro h
    exact (congrArg dx h).trans (dx_pull _)

theorem primitive_apply (f : A) (p : Plane) :
    (x * averageX f).1 p = ∫ s in (0 : ℝ)..p.1, f.1 (s, p.2) := by
  change p.1 * mean f.1 (0, p.2) (p.1 • ((1, 0) : Plane)) = _
  simpa [mean, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] using
    intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun s => f.1 (s, p.2)) p.1

@[simp] theorem dx_primitive (f : A) : dx (x * averageX f) = f := by
  apply Subtype.ext
  funext p
  have h := dx_apply (x * averageX f) p
  simp only [primitive_apply] at h
  have hc : Continuous (fun s => f.1 (s, p.2)) :=
    (smooth f).continuous.comp (continuous_id.prodMk continuous_const)
  exact h.unique (hc.integral_hasStrictDerivAt 0 p.1).hasDerivAt

end GlobalResolutions.Affine
