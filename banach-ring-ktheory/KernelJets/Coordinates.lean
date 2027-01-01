module

public import HUnital.FlatIdeals
public import KernelJets.Borel
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coordinates on the quotient of the line by a subgroup

Let `Γ` be a subgroup of `ℝ` and `p` a point of `ℝ ⧸ Γ`, for example a point of a circle. In this
library a coordinate at `p` is given by a smooth function `ψ` on the line such that `ψ 0` represents
`p` and `ψ' 0 ≠ 0` (`LocalParam Γ p`). If `ℝ ⧸ Γ` is a circle or the line, then `ψ` is near `0` the
inverse function of a coordinate in the usual sense. In this coordinate a function `F` on `ℝ ⧸ Γ`
becomes the function `y ↦ F (ψ y)`. The Taylor series of `F` at `p` is the Taylor series of this
function at `y = 0`, so it depends only on the values of `ψ` near `0`. The definition makes sense
for every subgroup `Γ`.

For every coordinate at a point of a circle with the value zero at this point there is such a
function `ψ` which agrees near `0` with the inverse function of the coordinate. In Lean: if a
function `c` on the line is smooth near a number `b` which represents `p`, and if `c b = 0` and
`c' b ≠ 0`, then there is a `ψ` which is inverse to `c` near the points `b` and `0`
(`LocalParam.exists_of_coordinate`), and the Taylor series defined with `ψ` is the Taylor series in
the coordinate `c` (`LocalParam.iteratedDeriv_comp_eq`).

The file also contains the Leibniz rule for the Taylor coefficients of a product
(`iteratedDeriv_mul_div_factorial`).
-/

@[expose] public section

open Filter HUnital Set Topology
open scoped ContDiff Nat

namespace KernelJets

section LocalInverse

/-- A function on the line which is smooth near `a` and has a nonzero derivative at `a` has a local
inverse near `a` which is the restriction of a smooth function on the line. -/
theorem exists_contDiff_localInverse {f : ℝ → ℝ} {a : ℝ} (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x)
    (hfa : deriv f a ≠ 0) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hf₀ : ContDiffAt ℝ ∞ f a := hf.self_of_nhds
  have hd (x : ℝ) (hx : ContDiffAt ℝ ∞ f x) : HasDerivAt f (deriv f x) x :=
    (hx.differentiableAt (by simp)).hasDerivAt
  let e : OpenPartialHomeomorph ℝ ℝ := hf₀.toOpenPartialHomeomorph f
    ((hd a hf₀).hasFDerivAt_equiv hfa) (by simp)
  have he : ⇑e = f := rfl
  have ha : a ∈ e.source := hf₀.mem_toOpenPartialHomeomorph_source _ _
  have hfae : f a ∈ e.target := hf₀.image_mem_toOpenPartialHomeomorph_target _ _
  have hea : e.symm (f a) = a := e.left_inv ha
  -- the inverse is smooth near `f a`
  have h₁ : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x ∧ deriv f x ≠ 0 := by
    have h₂ : ContinuousAt (deriv f) a :=
      (hf₀.derivWithin (m := 0) (by simp)).continuousAt
    exact hf.and (h₂.eventually_ne hfa)
  have h₃ : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ e.symm y := by
    have h₄ : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
      have h₅ := (e.symm.continuousAt hfae).tendsto
      rwa [hea] at h₅
    filter_upwards [h₄.eventually h₁, e.open_target.mem_nhds hfae] with y hy hye
    exact e.contDiffAt_symm_deriv hy.2 hye (hd _ hy.1) hy.1
  obtain ⟨r, hr₀, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h₃
  let χ : ContDiffBump (f a) := ⟨r / 2, r, half_pos hr₀, half_lt_self hr₀⟩
  have hχ : ∀ᶠ y in 𝓝 (f a), χ y • e.symm y = e.symm y := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  refine ⟨fun y ↦ χ y • e.symm y, contDiff_iff_contDiffAt.2 fun y ↦ ?_, ?_, ?_⟩
  · by_cases hy : y ∈ Metric.closedBall (f a) r
    · exact χ.contDiffAt.smul (hr hy)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
      rw [χ.zero_of_le_dist (not_le.1 hw).le, zero_smul]
  · filter_upwards [hf₀.continuousAt.eventually hχ, e.open_source.mem_nhds ha] with x hx hxe
    exact hx.trans (e.left_inv hxe)
  · filter_upwards [hχ, e.open_target.mem_nhds hfae] with y hy hye
    rw [hy]
    exact e.right_inv hye

end LocalInverse

/-- The Leibniz rule for the Taylor coefficients of a product of two functions on the line. -/
theorem iteratedDeriv_mul_div_factorial {f g : ℝ → ℂ} {n : ℕ} {y : ℝ} (hf : ContDiffAt ℝ n f y)
    (hg : ContDiffAt ℝ n g y) : iteratedDeriv n (fun y ↦ f y * g y) y / n ! =
      ∑ q ∈ Finset.antidiagonal n,
        iteratedDeriv q.1 f y / q.1 ! * (iteratedDeriv q.2 g y / q.2 !) := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have h (k : ℕ) : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  field_simp [h]

/-- A coordinate at the point `p` of `ℝ ⧸ Γ`, given by its inverse function near `0`: a smooth
function `ψ` on the line such that `ψ 0` represents `p` and `ψ' 0 ≠ 0`. Taylor series at `p` depend
only on the values of `ψ` near `0`. By `LocalParam.exists_of_coordinate`, for every coordinate at a
point of a circle with the value zero at this point there is a `ψ` which agrees near `0` with the
inverse function of the coordinate. -/
structure LocalParam (Γ : AddSubgroup ℝ) (p : ℝ ⧸ Γ) where
  /-- The function `ψ`. -/
  toFun : ℝ → ℝ
  /-- The function `ψ` is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The derivative of `ψ` at `0` is not zero. -/
  deriv_ne_zero : deriv toFun 0 ≠ 0
  /-- The number `ψ(0)` represents the point `p`. -/
  map_zero : (toFun 0 : ℝ ⧸ Γ) = p

namespace LocalParam

variable {Γ : AddSubgroup ℝ} {p : ℝ ⧸ Γ}

instance : CoeFun (LocalParam Γ p) fun _ ↦ ℝ → ℝ := ⟨toFun⟩

/-- The standard coordinate at the point represented by the number `b`: the function
`ψ(y) = b + y`. -/
def translation (Γ : AddSubgroup ℝ) (b : ℝ) : LocalParam Γ (b : ℝ ⧸ Γ) where
  toFun y := b + y
  contDiff := contDiff_const.add contDiff_id
  deriv_ne_zero := by simp
  map_zero := by rw [add_zero]

/-- Let `c` be a function on the line which is smooth near the number `b`, with `c b = 0` and
`c' b ≠ 0`. There is a `ψ : LocalParam Γ b` which is inverse to `c` near `b` and `0`. If `ℝ ⧸ Γ` is
a circle, then these functions `c` are the coordinates at the point represented by `b`. -/
theorem exists_of_coordinate {c : ℝ → ℝ} {b : ℝ} (hc : ∀ᶠ x in 𝓝 b, ContDiffAt ℝ ∞ c x)
    (hcb : c b = 0) (hc' : deriv c b ≠ 0) :
    ∃ ψ : LocalParam Γ (b : ℝ ⧸ Γ), ψ 0 = b ∧ (∀ᶠ x in 𝓝 b, ψ (c x) = x) ∧
      ∀ᶠ y in 𝓝 0, c (ψ y) = y := by
  obtain ⟨g, hg, hgc, hcg⟩ := exists_contDiff_localInverse hc hc'
  have hg₀ : g 0 = b := hcb ▸ hgc.self_of_nhds
  rw [hcb] at hcg
  refine ⟨⟨g, hg, fun h ↦ ?_, by rw [hg₀]⟩, hg₀, hgc, hcg⟩
  have h₁ : HasDerivAt g 0 (c b) := by
    rw [hcb]
    simpa only [h] using (hg.differentiable (by simp) 0).hasDerivAt
  have h₂ : HasDerivAt (fun x ↦ g (c x)) (0 * deriv c b) b :=
    h₁.comp b (hc.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have h₃ : HasDerivAt (fun x ↦ g (c x)) 1 b := (hasDerivAt_id b).congr_of_eventuallyEq hgc
  exact zero_ne_one ((zero_mul _).symm.trans (h₂.unique h₃))

/-- Let `c` and `ψ` be as in `exists_of_coordinate`, and let `f` be a function with `f x = F (c x)`
for all `x` near `b`. Then the functions `y ↦ f (ψ y)` and `F` are equal near `0`, so they have the
same derivatives at `0`. So the Taylor series of a smooth function which is defined with `ψ` is its
Taylor series in the coordinate `c`. -/
theorem iteratedDeriv_comp_eq {c : ℝ → ℝ} {b : ℝ} (ψ : LocalParam Γ (b : ℝ ⧸ Γ)) (hψ : ψ 0 = b)
    (hc : ∀ᶠ y in 𝓝 0, c (ψ y) = y) {f F : ℝ → ℂ} (hf : ∀ᶠ x in 𝓝 b, f x = F (c x)) (j : ℕ) :
    iteratedDeriv j (fun y ↦ f (ψ y)) 0 = iteratedDeriv j F 0 := by
  have h := ψ.contDiff.continuous.tendsto 0
  rw [hψ] at h
  refine EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [h.eventually hf, hc] with y hy₁ hy₂
  rw [hy₁, hy₂]

end LocalParam

end KernelJets
