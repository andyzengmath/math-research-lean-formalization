module

public import Resolution.Analysis.Hadamard
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Functions that are divisible by all powers of a function

A smooth function with compact support that is divisible by all powers of `f` can be composed with
maps that have `f` in the denominator, provided that they preserve `f`. The composition is smooth.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Resolution

variable {X Y G G' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
  [NormedSpace ℝ G']

/-- The map `w` has compact support, vanishes at the zeros of `f`, and its quotients by all powers
of `f` are smooth. -/
structure FlatFor (f : X → ℝ) (w : X → G) : Prop where
  support : HasCompactSupport w
  zero : ∀ x, f x = 0 → w x = 0
  smooth : ∀ k : ℕ, ContDiff ℝ ∞ fun x ↦ (f x)⁻¹ ^ k • w x

namespace FlatFor

variable {f : X → ℝ} {w w' : X → G}

theorem contDiff (h : FlatFor f w) : ContDiff ℝ ∞ w := by
  simpa using h.smooth 0

theorem zero_fun : FlatFor f (fun _ : X ↦ (0 : G)) :=
  ⟨.zero, fun _ _ ↦ rfl, fun _ ↦ by simpa using contDiff_const⟩

theorem add (h : FlatFor f w) (h' : FlatFor f w') : FlatFor f fun x ↦ w x + w' x where
  support := h.support.add h'.support
  zero x hx := by simp [h.zero x hx, h'.zero x hx]
  smooth k := by simpa only [smul_add] using (h.smooth k).add (h'.smooth k)

theorem sum {ι : Type*} {s : Finset ι} {w : ι → X → G} (h : ∀ i ∈ s, FlatFor f (w i)) :
    FlatFor f fun x ↦ ∑ i ∈ s, w i x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction w (FlatFor f) (fun _ _ ↦ add) zero_fun h

theorem smul {a : X → ℝ} (ha : ContDiff ℝ ∞ a) (h : FlatFor f w) :
    FlatFor f fun x ↦ a x • w x where
  support := h.support.smul_left
  zero x hx := by simp [h.zero x hx]
  smooth k := by simpa only [smul_comm (a _)] using ha.fun_smul (h.smooth k)

theorem clm_comp (h : FlatFor f w) (L : G →L[ℝ] G') : FlatFor f fun x ↦ L (w x) where
  support := h.support.comp_left L.map_zero
  zero x hx := by simp [h.zero x hx]
  smooth k := by simpa only [map_smul] using L.contDiff.fun_comp (h.smooth k)

/-- The quotient by a power of `f` is again divisible by all powers of `f`. -/
theorem div (h : FlatFor f w) (k : ℕ) : FlatFor f fun x ↦ (f x)⁻¹ ^ k • w x where
  support := h.support.smul_left
  zero x hx := by simp [h.zero x hx]
  smooth j := by simpa only [smul_smul, ← pow_add] using h.smooth (j + k)

/-- The map `w` is the product of a power of `f` and its quotient by this power, also at the zeros
of `f`. -/
theorem pow_smul_div (h : FlatFor f w) (k : ℕ) (x : X) : f x ^ k • (f x)⁻¹ ^ k • w x = w x := by
  rcases eq_or_ne (f x) 0 with hx | hx <;> simp [hx, h.zero x]

/-- A function with compact support that starts an infinite chain `r k = f • r (k + 1)` of smooth
functions is divisible by all powers of `f`. -/
theorem of_chain {r : ℕ → X → G} (support : HasCompactSupport (r 0))
    (smooth : ∀ k, ContDiff ℝ ∞ (r k)) (step : ∀ k x, r k x = f x • r (k + 1) x) :
    FlatFor f (r 0) where
  support := support
  zero x h := by rw [step, h, zero_smul]
  smooth k := by
    have quotient (x : X) : (f x)⁻¹ ^ k • r 0 x = r k x := by
      obtain zero | ne := eq_or_ne (f x) 0
      · have (k : ℕ) : r k x = 0 := by rw [step, zero, zero_smul]
        rw [this, this, smul_zero]
      · induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_smul, ih, step k, inv_smul_smul₀ ne]
    simpa only [quotient] using smooth k

/-- The product rule for `w = f ^ (k + 1) • W`, where `W` is the quotient of `w` by
`f ^ (k + 1)`. -/
private theorem fderiv_eq (h : FlatFor f w) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : X) :
    fderiv ℝ w x = f x ^ k • (f x • fderiv ℝ (fun x ↦ (f x)⁻¹ ^ (k + 1) • w x) x +
      (k + 1) • (fderiv ℝ f x).smulRight ((f x)⁻¹ ^ (k + 1) • w x)) := by
  have der := ((hf.differentiable (by simp) x).hasFDerivAt.pow (k + 1)).fun_smul
    ((h.smooth (k + 1)).differentiable (by simp) x).hasFDerivAt
  simp only [h.pow_smul_div] at der
  rw [der.fderiv]
  ext v
  simp
  module

theorem fderiv (h : FlatFor f w) (hf : ContDiff ℝ ∞ f) : FlatFor f (fderiv ℝ w) := by
  refine ⟨h.support.fderiv (𝕜 := ℝ), fun x hx ↦ by simp [h.fderiv_eq hf 0, hx], fun k ↦ ?_⟩
  have smooth := (hf.fun_smul ((h.smooth (k + 1)).fderiv_right (m := ∞) le_rfl)).add
    (((hf.fderiv_right (m := ∞) le_rfl).smulRight (h.smooth (k + 1))).const_smul (k + 1))
  convert smooth using 2 with x
  rcases eq_or_ne (f x) 0 with hx | hx <;> simp [h.fderiv_eq hf k, hx]

/-- The chain rule for `w ∘ Ψ`, where `Ψ` has the derivative `(f (Ψ y))⁻¹ ^ 2 • A` at `y`; if
`f (Ψ y) = 0`, it suffices that `f ∘ Ψ` is differentiable at `y`. -/
private theorem hasFDerivAt_comp (h : FlatFor f w) {Ψ : Y → X} {y : Y} {A : Y →L[ℝ] X}
    (hΨ : DifferentiableAt ℝ (fun y ↦ f (Ψ y)) y)
    (der : f (Ψ y) ≠ 0 → HasFDerivAt Ψ ((f (Ψ y))⁻¹ ^ 2 • A) y) :
    HasFDerivAt (fun y ↦ w (Ψ y)) (((f (Ψ y))⁻¹ ^ 2 • _root_.fderiv ℝ w (Ψ y)) ∘L A) y := by
  rcases eq_or_ne (f (Ψ y)) 0 with hy | hy
  · -- The composition is bounded by a multiple of `(f ∘ Ψ) ^ 2`, so its derivative at `y` is zero.
    obtain ⟨C, hC⟩ := (h.smooth 2).continuous.bounded_above_of_compact_support (h.div 2).support
    have bound : (fun y ↦ (f (Ψ y))⁻¹ ^ 2 • w (Ψ y)) =O[𝓝 y] fun _ ↦ (1 : ℝ) :=
      .of_bound C (.of_forall fun y ↦ by simpa using hC (Ψ y))
    have := (hΨ.isBigO_sub.norm_right.pow 2).smul bound
    simp only [hy, sub_zero, h.pow_smul_div, smul_eq_mul, mul_one] at this
    exact (this.hasFDerivAt one_lt_two).congr_fderiv (by simp [hy])
  · refine ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp y (der hy)).congr_fderiv ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

/-- The composition of `w` with a map `Ψ` is smooth if `f ∘ Ψ` is differentiable and the derivative
of `Ψ` outside the zeros of `f ∘ Ψ` is the quotient of a smooth map by `(f ∘ Ψ) ^ 2`. -/
private theorem contDiff_comp_of_hasFDerivAt (h : FlatFor f w) (hf : ContDiff ℝ ∞ f) {Ψ : Y → X}
    {α : Y → Y →L[ℝ] X} (hα : ContDiff ℝ ∞ α) (hΨ : Differentiable ℝ fun y ↦ f (Ψ y))
    (der : ∀ y, f (Ψ y) ≠ 0 → HasFDerivAt Ψ ((f (Ψ y))⁻¹ ^ 2 • α y) y) :
    ContDiff ℝ ∞ fun y ↦ w (Ψ y) := by
  refine contDiff_infty.mpr fun m ↦ ?_
  induction m generalizing G with
  | zero =>
    exact contDiff_zero.mpr <| continuous_iff_continuousAt.mpr fun y ↦
      (h.hasFDerivAt_comp (hΨ y) (der y)).continuousAt
  | succ m ih =>
    exact contDiff_succ_iff_hasFDerivAt.mpr ⟨_, (ih ((h.fderiv hf).div 2)).clm_comp
      (contDiff_infty.mp hα m), fun y ↦ h.hasFDerivAt_comp (hΨ y) (der y)⟩

/-- The composition of `w` with a map `L + φ⁻¹ N` that takes `f` to `φ` is smooth. -/
theorem contDiff_comp (h : FlatFor f w) (hf : ContDiff ℝ ∞ f) {φ : Y → ℝ} {L N : Y → X}
    (hφ : ContDiff ℝ ∞ φ) (hL : ContDiff ℝ ∞ L) (hN : ContDiff ℝ ∞ N)
    (val : ∀ y, f (L y + (φ y)⁻¹ • N y) = φ y) :
    ContDiff ℝ ∞ fun y ↦ w (L y + (φ y)⁻¹ • N y) := by
  have dφ := hφ.differentiable (by simp)
  refine h.contDiff_comp_of_hasFDerivAt hf (α := fun y ↦ φ y ^ 2 • _root_.fderiv ℝ L y +
    φ y • _root_.fderiv ℝ N y - (_root_.fderiv ℝ φ y).smulRight (N y)) (by fun_prop)
    (by simpa only [val] using dφ) fun y hy ↦ ?_
  rw [val] at hy ⊢
  have dL := (hL.differentiable (by simp) y).hasFDerivAt
  have dN := (hN.differentiable (by simp) y).hasFDerivAt
  have inv := (hasDerivAt_inv hy).comp_hasFDerivAt y (dφ y).hasFDerivAt
  refine (dL.fun_add (inv.fun_smul dN)).congr_fderiv ?_
  ext v
  simp
  match_scalars <;> field_simp

end FlatFor

end Resolution
