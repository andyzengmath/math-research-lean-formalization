module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Division by a function which vanishes slowly

Let `r` be a smooth real function on a normed space `X`. Suppose that `f` is smooth and that every
derivative of `f`, including `f` itself, is locally `O(r ^ N)` for every `N`. Then the function
`f / r ^ s`, with the value zero where `r` vanishes, has the same property for every `s`. In
particular it is smooth. See `contDiff_inv_pow_smul` and `isBigO_iteratedFDeriv_inv_pow_smul`.

The proof is an induction on the order of differentiability. It uses that the formula
`D(f / r) = D f / r - (D r · f) / r²` also holds at the zeros of `r`, where both sides are zero.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped ContDiff

namespace HUnital

universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type v} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {r : X → ℝ} {f g : X → G} {n : ℕ}

/-- The function `f` is `n` times continuously differentiable, and its derivatives up to the order
`n` are locally `O(r ^ N)` for every `N`. -/
def IsRapid (r : X → ℝ) (n : ℕ) (f : X → G) : Prop :=
  ContDiff ℝ n f ∧ ∀ j ≤ n, ∀ (N : ℕ) (x : X), iteratedFDeriv ℝ j f =O[𝓝 x] fun y ↦ r y ^ N

namespace IsRapid

theorem isBigO (hf : IsRapid r n f) (N : ℕ) (x : X) : f =O[𝓝 x] fun y ↦ r y ^ N :=
  (isBigO_of_le _ fun y ↦ (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := y)).ge).trans
    (hf.2 0 n.zero_le N x)

theorem mono {m : ℕ} (hf : IsRapid r n f) (hmn : m ≤ n) : IsRapid r m f :=
  ⟨hf.1.of_le (by exact_mod_cast hmn), fun j hj ↦ hf.2 j (hj.trans hmn)⟩

theorem sub (hf : IsRapid r n f) (hg : IsRapid r n g) : IsRapid r n fun x ↦ f x - g x := by
  refine ⟨hf.1.sub hg.1, fun j hj N x ↦ ?_⟩
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  have h : iteratedFDeriv ℝ j (fun x ↦ f x - g x) =
      fun x ↦ iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x :=
    funext fun y ↦ iteratedFDeriv_sub_apply (hf.1.of_le hj').contDiffAt (hg.1.of_le hj').contDiffAt
  rw [h]
  exact (hf.2 j hj N x).sub (hg.2 j hj N x)

theorem fderiv (hf : IsRapid r (n + 1) f) : IsRapid r n (fderiv ℝ f) :=
  ⟨hf.1.fderiv_right (by norm_cast), fun j hj N x ↦
    (isBigO_of_le _ fun _ ↦ norm_iteratedFDeriv_fderiv.le).trans
      (hf.2 (j + 1) (Nat.succ_le_succ hj) N x)⟩

theorem of_fderiv (hd : Differentiable ℝ f) (h₀ : ∀ (N : ℕ) (x : X), f =O[𝓝 x] fun y ↦ r y ^ N)
    (hf : IsRapid r n (_root_.fderiv ℝ f)) : IsRapid r (n + 1) f := by
  refine ⟨by exact_mod_cast contDiff_succ_iff_fderiv.2 ⟨hd, by simp, hf.1⟩, fun j hj N x ↦ ?_⟩
  cases j with
  | zero => exact (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_zero.le).trans (h₀ N x)
  | succ j =>
    exact (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_fderiv.ge).trans
      (hf.2 j (Nat.le_of_succ_le_succ hj) N x)

/-- The product with a smooth function, for any continuous bilinear product. -/
theorem bilinear {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (L : E →L[ℝ] G →L[ℝ] H) {h : X → E} (hh : ContDiff ℝ ∞ h)
    (hf : IsRapid r n f) : IsRapid r n fun x ↦ L (h x) (f x) := by
  have hh' : ContDiff ℝ n h := hh.of_le (by exact_mod_cast le_top)
  refine ⟨L.isBoundedBilinearMap.contDiff.comp₂ hh' hf.1, fun j hj N x ↦ ?_⟩
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  refine (isBigO_of_le (g := fun y ↦ ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
    ‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (j - i) f y‖) _ fun y ↦
      (L.norm_iteratedFDeriv_le_of_bilinear hh' hf.1 y hj').trans (le_abs_self _)).trans ?_
  refine IsBigO.const_mul_left (IsBigO.fun_sum fun i _ ↦ ?_) _
  have h₁ : (fun y ↦ (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h y‖) =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
    ((hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousAt.isBigO_one
      ℝ).const_mul_left _
  simpa only [one_mul] using h₁.mul (hf.2 (j - i) ((Nat.sub_le _ _).trans hj) N x).norm_left

end IsRapid

omit [NormedSpace ℝ X] in
theorem isBigO_inv_smul (hf : ∀ (N : ℕ) (x : X), f =O[𝓝 x] fun y ↦ r y ^ N) (N : ℕ) (x : X) :
    (fun y ↦ (r y)⁻¹ • f y) =O[𝓝 x] fun y ↦ r y ^ N := by
  refine ((isBigO_refl (fun y ↦ (r y)⁻¹) (𝓝 x)).smul (hf (N + 1) x)).trans
    (isBigO_of_le _ fun y ↦ ?_)
  rcases eq_or_ne (r y) 0 with hy | hy
  · simp [hy]
  · rw [smul_eq_mul, pow_succ', inv_mul_cancel_left₀ hy]

/-- The derivative of `f / r`, also at the zeros of `r`. -/
theorem hasFDerivAt_inv_smul (hr : Differentiable ℝ r) (hd : Differentiable ℝ f)
    (hf : ∀ (N : ℕ) (x : X), f =O[𝓝 x] fun y ↦ r y ^ N) (x : X) :
    HasFDerivAt (fun y ↦ (r y)⁻¹ • f y)
      ((r x)⁻¹ • (fderiv ℝ f x - (r x)⁻¹ • (fderiv ℝ r x).smulRight (f x))) x := by
  rcases eq_or_ne (r x) 0 with hx | hx
  · rw [hx, inv_zero, zero_smul]
    refine IsBigO.hasFDerivAt (n := 2) ((isBigO_inv_smul hf 2 x).trans ?_) one_lt_two
    have h : r =O[𝓝 x] fun y ↦ ‖y - x‖ := by
      simpa only [hx, sub_zero] using (hr x).hasFDerivAt.isBigO_sub.norm_right
    exact h.pow 2
  · have h : HasFDerivAt (fun y ↦ (r y)⁻¹) (-(r x ^ 2)⁻¹ • fderiv ℝ r x) x :=
      (hasDerivAt_inv hx).comp_hasFDerivAt x (hr x).hasFDerivAt
    convert h.smul (hd x).hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (r x)⁻¹ • (fderiv ℝ f x v - (r x)⁻¹ • fderiv ℝ r x v • f x) =
      (r x)⁻¹ • fderiv ℝ f x v + (-(r x ^ 2)⁻¹ * fderiv ℝ r x v) • f x
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring

namespace IsRapid

theorem inv_smul_zero (hr : ContDiff ℝ ∞ r) (hf : IsRapid r 0 f) :
    IsRapid r 0 fun x ↦ (r x)⁻¹ • f x := by
  refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦ ?_), fun j hj N x ↦ ?_⟩
  · rcases eq_or_ne (r x) 0 with hx | hx
    · have h : Tendsto (fun y ↦ r y ^ 1) (𝓝 x) (𝓝 0) := by
        simpa only [pow_one, hx] using hr.continuous.tendsto x
      change Tendsto _ (𝓝 x) (𝓝 ((r x)⁻¹ • f x))
      rw [hx, inv_zero, zero_smul]
      exact (isBigO_inv_smul hf.isBigO 1 x).trans_tendsto h
    · exact (hr.continuous.continuousAt.inv₀ hx).smul hf.1.continuous.continuousAt
  · rw [Nat.le_zero.1 hj]
    exact (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_zero.le).trans (isBigO_inv_smul hf.isBigO N x)

theorem inv_smul_succ (hr : ContDiff ℝ ∞ r) (hf : IsRapid r (n + 1) f)
    (ih : ∀ g : X → X →L[ℝ] G, IsRapid r n g → IsRapid r n fun x ↦ (r x)⁻¹ • g x) :
    IsRapid r (n + 1) fun x ↦ (r x)⁻¹ • f x := by
  have hd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have h := hasFDerivAt_inv_smul (hr.differentiable (by simp)) hd hf.isBigO
  refine of_fderiv (fun x ↦ (h x).differentiableAt) (isBigO_inv_smul hf.isBigO) ?_
  rw [funext fun x ↦ (h x).fderiv]
  have h₁ : IsRapid r n fun x ↦ StrongDual.smulRightL ℝ X G (_root_.fderiv ℝ r x) (f x) :=
    (hf.mono n.le_succ).bilinear _ (hr.fderiv_right (by simp))
  exact ih _ (hf.fderiv.sub (ih _ h₁))

/-- The quotient `f / r` has the same property as `f`. -/
theorem inv_smul (hr : ContDiff ℝ ∞ r) (hf : IsRapid r n f) :
    IsRapid r n fun x ↦ (r x)⁻¹ • f x := by
  -- the induction needs a class of spaces which contains `X →L[ℝ] E` with every `E`
  have key (n : ℕ) (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E)
      (hg : IsRapid r n g) : IsRapid r n fun x ↦ (r x)⁻¹ • g x := by
    induction n generalizing E with
    | zero => exact hg.inv_smul_zero hr
    | succ n ih => exact hg.inv_smul_succ hr (ih _)
  cases n with
  | zero => exact hf.inv_smul_zero hr
  | succ n => exact hf.inv_smul_succ hr (key n _)

theorem inv_pow_smul (hr : ContDiff ℝ ∞ r) (hf : IsRapid r n f) (s : ℕ) :
    IsRapid r n fun x ↦ (r x ^ s)⁻¹ • f x := by
  induction s with
  | zero => simpa only [pow_zero, inv_one, one_smul] using hf
  | succ s ih => simpa only [smul_smul, pow_succ', mul_inv] using ih.inv_smul hr

end IsRapid

/-- Let `r` be smooth, and let every derivative of the smooth function `f`, including `f` itself, be
locally `O(r ^ N)` for every `N`. Then `f / r ^ s`, with the value zero where `r` vanishes, is
smooth. -/
theorem contDiff_inv_pow_smul (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (h : ∀ (j N : ℕ) (x : X), iteratedFDeriv ℝ j f =O[𝓝 x] fun y ↦ r y ^ N) (s : ℕ) :
    ContDiff ℝ ∞ fun x ↦ (r x ^ s)⁻¹ • f x :=
  contDiff_infty.2 fun n ↦ (IsRapid.inv_pow_smul (n := n) hr
    ⟨hf.of_le (by exact_mod_cast le_top), fun j _ ↦ h j⟩ s).1

/-- Let `r` be smooth, and let every derivative of the smooth function `f`, including `f` itself, be
locally `O(r ^ N)` for every `N`. Then the same holds for `f / r ^ s`. -/
theorem isBigO_iteratedFDeriv_inv_pow_smul (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (h : ∀ (j N : ℕ) (x : X), iteratedFDeriv ℝ j f =O[𝓝 x] fun y ↦ r y ^ N) (s j N : ℕ) (x : X) :
    iteratedFDeriv ℝ j (fun x ↦ (r x ^ s)⁻¹ • f x) =O[𝓝 x] fun y ↦ r y ^ N :=
  (IsRapid.inv_pow_smul (n := j) hr
    ⟨hf.of_le (by exact_mod_cast le_top), fun j _ ↦ h j⟩ s).2 j le_rfl N x

end HUnital
