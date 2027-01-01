module

public import GlobalResolutions.SmoothDivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of the smooth functions on the real line

Let `A` be the algebra of the smooth functions on the real line, and let `x` be the coordinate
function. We show that the derivations of `A` are the vector fields on the line.

* `GlobalResolutions.RealLine.ddx`: the derivation `d / dx` of `A`. It satisfies `d x / dx = 1`
  (`GlobalResolutions.RealLine.ddx_coordinate`).
* `GlobalResolutions.RealLine.derivation_eq_smul_ddx`: every derivation `δ` of `A` over `ℝ` is equal
  to `(δ x) d / dx`. So the module of derivations is free with the basis `d / dx`
  (`GlobalResolutions.RealLine.bijective_smul_ddx`).

The corresponding theorems for manifolds are in `GlobalResolutions.SmoothFunctionDerivations` and in
`GlobalResolutions.VectorFieldDerivations`.

The derivation `δ` is an arbitrary linear map with the Leibniz rule. Its value on a function `f` at
a point `p` depends only on the first derivative of `f` at `p` by Hadamard's lemma
`f = f p + (x - p) g` with a smooth function `g` and `g p = f' p`.
-/

@[expose] public section

open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.RealLine

/-- The algebra of the smooth functions on the real line. -/
abbrev Functions : Type := C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯

theorem contDiff (f : Functions) : ContDiff ℝ ∞ f := f.contMDiff.contDiff

/-- A smooth function in the sense of calculus as an element of the algebra of smooth functions. -/
def ofContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Functions := ⟨f, hf.contMDiff⟩

/-- The coordinate function `x` of the real line. -/
def coordinate : Functions := ofContDiff id contDiff_id

theorem coordinate_apply (p : ℝ) : coordinate p = p := rfl

/-- The derivation `d / dx` of the algebra of the smooth functions on the real line. -/
def ddx : Derivation ℝ Functions Functions where
  toFun f := ofContDiff (fun p => fderiv ℝ f p 1) (Smooth.smooth_direction (contDiff f) 1)
  map_add' f g := by
    ext p
    change fderiv ℝ (f + g : ℝ → ℝ) p 1 = _
    rw [fderiv_add ((contDiff f).differentiable (by simp) _)
      ((contDiff g).differentiable (by simp) _)]
    rfl
  map_smul' c f := by
    ext p
    change fderiv ℝ (c • f : ℝ → ℝ) p 1 = _
    rw [fderiv_const_smul ((contDiff f).differentiable (by simp) _)]
    rfl
  map_one_eq_zero' := by
    ext p
    change fderiv ℝ (fun _ : ℝ => (1 : ℝ)) p 1 = 0
    rw [fderiv_const_apply]
    rfl
  leibniz' f g := by
    ext p
    change fderiv ℝ (f * g : ℝ → ℝ) p 1 = _
    rw [fderiv_mul ((contDiff f).differentiable (by simp) _)
      ((contDiff g).differentiable (by simp) _)]
    rfl

theorem ddx_apply (f : Functions) (p : ℝ) : ddx f p = deriv f p := rfl

/-- The derivative of the coordinate function is one. -/
theorem ddx_coordinate : ddx coordinate = 1 := by
  ext p
  exact (ddx_apply _ p).trans (deriv_id p)

/-- **The derivations of the smooth functions on the real line are the vector fields.** Every
derivation `δ` of this algebra is the multiple `δ x • d / dx` of the derivation `d / dx`. No
continuity of `δ` is assumed. -/
theorem derivation_eq_smul_ddx (δ : Derivation ℝ Functions Functions) :
    δ = δ coordinate • ddx := by
  ext f p
  -- Hadamard's lemma at the point `p`: `f = f p + (x - p) g` with `g p = f' p`
  let g : Functions := ofContDiff (fun q => Smooth.mean (fun r => fderiv ℝ f r 1) p (q - p))
    (Smooth.smooth_mean (Smooth.smooth_direction (contDiff f) 1) contDiff_const
      (contDiff_id.sub contDiff_const))
  have hg : g p = ddx f p :=
    (congrArg (Smooth.mean (fun r => fderiv ℝ f r 1) p) (sub_self p)).trans
      (Smooth.mean_zero _ _)
  have h : f - algebraMap ℝ Functions (f p) =
      (coordinate - algebraMap ℝ Functions p) * g := by
    ext q
    have h := Smooth.sub_eq_mul_mean (contDiff f) p 1 (q - p)
    rw [smul_eq_mul, mul_one, add_sub_cancel] at h
    exact h
  have h' := congrArg (fun a : Functions => a p) (congrArg δ h)
  rw [map_sub, δ.map_algebraMap, sub_zero, δ.leibniz, map_sub, δ.map_algebraMap, sub_zero] at h'
  change δ f p = (p - p) * δ g p + g p * δ coordinate p at h'
  rw [h', sub_self, zero_mul, zero_add, hg, mul_comm]
  rfl

/-- **The module of derivations is free with the basis `d / dx`.** Every derivation of the algebra
of the smooth functions on the real line is equal to `f d / dx` for exactly one smooth function
`f`. -/
theorem bijective_smul_ddx : Function.Bijective fun f : Functions => f • ddx := by
  refine ⟨fun f g h => ?_, fun δ => ⟨δ coordinate, (derivation_eq_smul_ddx δ).symm⟩⟩
  have h' := congrArg (fun D : Derivation ℝ Functions Functions => D coordinate) h
  change f * ddx coordinate = g * ddx coordinate at h'
  rwa [ddx_coordinate, mul_one, mul_one] at h'

end GlobalResolutions.RealLine
