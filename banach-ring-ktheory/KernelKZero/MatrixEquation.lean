module

public import BanachK.MatrixNorm
public import KernelKZero.IntegralEquation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The integral equation for the quasi-inverse of a matrix of kernels

Let `s(x, u, v)` be a square matrix of smooth complex functions, where `u` and `v` are real numbers
and `x` is a parameter in a normed space. The row sums of a matrix are the sums of the absolute
values of the entries in one row. If the row sums of `s` are small on `[a, b] × [a, b]`, then the
integral equation

`t(x, u, v) + s(x, u, v) + ∫ s(x, u, w) t(x, w, v) dw = 0`

with the integral over `[a, b]` has a solution `t` which is smooth in all variables
(`exists_solution`). It follows from `exists_contDiff_solution` for the Banach algebra
`MatrixAlgebra n` of the complex matrices, where `v` is a second parameter. The values of a
continuous solution for `u` in `[a, b]` are unique, and there is a bound for them
(`row_sum_le_of_solution` and `solution_eq_zero`). So if `s` is periodic in `x` and in `v`, then the
solution is periodic in `x` and in `v` too (`solution_congr`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace KernelKZero

section Interval

/-- Lebesgue measure on the interval `[a, b]`. -/
noncomputable def intervalMeasure (a b : ℝ) : Measure (Icc a b) := volume.comap Subtype.val

variable {a b : ℝ}

theorem intervalMeasure_univ : intervalMeasure a b univ = ENNReal.ofReal (b - a) := by
  rw [intervalMeasure, comap_subtypeVal_apply measurableSet_Icc, image_univ, Subtype.range_coe,
    Real.volume_Icc]

instance : IsFiniteMeasure (intervalMeasure a b) := ⟨by
  rw [intervalMeasure_univ]
  exact ENNReal.ofReal_lt_top⟩

theorem intervalMeasure_real_univ (h : a ≤ b) : (intervalMeasure a b).real univ = b - a := by
  rw [measureReal_def, intervalMeasure_univ, ENNReal.toReal_ofReal (sub_nonneg.2 h)]

theorem integral_intervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ w, f w ∂(intervalMeasure a b) = ∫ w in Icc a b, f w :=
  integral_subtype_comap measurableSet_Icc f

end Interval

section MatrixAlgebra

/-- The complex `n × n` matrices as a Banach algebra, with the maximal row sum norm. -/
def MatrixAlgebra (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

namespace MatrixAlgebra

open scoped Matrix.Norms.Operator
open BanachK

variable {n : ℕ}

noncomputable instance : NormedRing (MatrixAlgebra n) :=
  inferInstanceAs (NormedRing (Matrix (Fin n) (Fin n) ℂ))

noncomputable instance : NormedAlgebra ℝ (MatrixAlgebra n) :=
  inferInstanceAs (NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ))

instance : FiniteDimensional ℝ (MatrixAlgebra n) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ))

instance : CompleteSpace (MatrixAlgebra n) := FiniteDimensional.completeSpace ℝ _

/-- The matrix with the given entries. -/
def of (f : Fin n → Fin n → ℂ) : MatrixAlgebra n := Matrix.of f

/-- The entries of a matrix as continuous linear functions. -/
noncomputable def entry (k l : Fin n) : MatrixAlgebra n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ k l)

theorem ext {M N : MatrixAlgebra n} (h : ∀ k l, entry k l M = entry k l N) : M = N :=
  Matrix.ext h

theorem entry_mul (M N : MatrixAlgebra n) (k l : Fin n) :
    entry k l (M * N) = ∑ m, entry k m M * entry m l N :=
  Matrix.mul_apply (M := (M : Matrix (Fin n) (Fin n) ℂ)) (N := N) (i := k) (k := l)

theorem row_sum_le (M : MatrixAlgebra n) (k : Fin n) : ∑ l, ‖entry k l M‖ ≤ ‖M‖ :=
  row_sum_le_norm (R := ℂ) M k

theorem norm_le {M : MatrixAlgebra n} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, ∑ l, ‖entry k l M‖ ≤ r) :
    ‖M‖ ≤ r :=
  norm_le_of_row_sum_le (R := ℂ) hr h

/-- A function with values in the complex matrices is smooth if its entries are smooth. -/
theorem contDiff_of {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Fin n → Fin n → X → ℂ} (hf : ∀ k l, ContDiff ℝ ∞ (f k l)) :
    ContDiff ℝ ∞ fun x ↦ of fun k l ↦ f k l x := by
  let L (k l : Fin n) : ℂ →L[ℝ] MatrixAlgebra n :=
    LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ k l)
  have h : (fun x ↦ of fun k l ↦ f k l x) = fun x ↦ ∑ k, ∑ l, L k l (f k l x) :=
    funext fun x ↦ Matrix.matrix_eq_sum_single (Matrix.of fun k l ↦ f k l x)
  rw [h]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ (L k l).contDiff.comp (hf k l)

/-- A function with values in the complex matrices is continuous if its entries are continuous. -/
theorem continuous_of {X : Type*} [TopologicalSpace X] {f : Fin n → Fin n → X → ℂ}
    (hf : ∀ k l, Continuous (f k l)) : Continuous fun x ↦ of fun k l ↦ f k l x := by
  let L (k l : Fin n) : ℂ →L[ℝ] MatrixAlgebra n :=
    LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ k l)
  have h : (fun x ↦ of fun k l ↦ f k l x) = fun x ↦ ∑ k, ∑ l, L k l (f k l x) :=
    funext fun x ↦ Matrix.matrix_eq_sum_single (Matrix.of fun k l ↦ f k l x)
  rw [h]
  exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
    (L k l).continuous.comp (hf k l)

/-- The entries of an integral over `[a, b]` of a product of two matrices. -/
theorem entry_integral_mul {a b : ℝ} (S T : C(Icc a b, MatrixAlgebra n)) (k l : Fin n) :
    entry k l (∫ w, S w * T w ∂(intervalMeasure a b)) =
      ∑ m, ∫ w, entry k m (S w) * entry m l (T w) ∂(intervalMeasure a b) := by
  have h := (entry k l).integral_comp_comm
    (integrable_continuousMap (intervalMeasure a b) (S * T))
  refine h.symm.trans ?_
  rw [← integral_finsetSum]
  · exact integral_congr_ae (.of_forall fun w ↦ entry_mul (S w) (T w) k l)
  · intro m _
    exact (((entry k m).continuous.comp S.continuous).mul
      ((entry m l).continuous.comp T.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end MatrixAlgebra

end MatrixAlgebra

section Equation

open MatrixAlgebra

variable {n : ℕ} {a b θ : ℝ}

/-- **The bound for the solution of the integral equation.** Let `s` be a continuous matrix of
kernels with `(b - a) ∑ l, |s k l (u, w)| ≤ θ < 1` for every `k` and for all `u` and `w` in
`[a, b]`. Let `f k l` and `g k l` be continuous functions with
`f k l u + ∑ m, ∫ s k m (u, w) f m l w dw = g k l u` for all `u` in `[a, b]`, where the integral is
over `[a, b]`. If `∑ l, |g k l u| ≤ C` for every `k` and for all `u` in `[a, b]`, then
`(1 - θ) ∑ l, |f k l u| ≤ C` for every `k` and for all `u` in `[a, b]`. In particular, `f` vanishes
on `[a, b]` if `g` does. -/
theorem row_sum_le_of_solution {C : ℝ} (hθ : θ < 1) {s : Fin n → Fin n → ℝ × ℝ → ℂ}
    (hs : ∀ k l, Continuous (s k l))
    (hsθ : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, ∀ k, (b - a) * ∑ l, ‖s k l (u, w)‖ ≤ θ)
    {f g : Fin n → Fin n → ℝ → ℂ} (hf : ∀ k l, Continuous (f k l)) (hg : ∀ k l, Continuous (g k l))
    (h : ∀ k l, ∀ u ∈ Icc a b,
      f k l u + ∑ m, ∫ w in Icc a b, s k m (u, w) * f m l w = g k l u)
    (hgC : ∀ k, ∀ u ∈ Icc a b, ∑ l, ‖g k l u‖ ≤ C) (k : Fin n) {u : ℝ} (hu : u ∈ Icc a b) :
    (1 - θ) * ∑ l, ‖f k l u‖ ≤ C := by
  have hab : a ≤ b := hu.1.trans hu.2
  have hC : 0 ≤ C := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hgC k u hu)
  have hθ₀ : 0 ≤ θ := (mul_nonneg (sub_nonneg.2 hab) (Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _)).trans (hsθ u hu u hu k)
  -- the equation in the space of continuous functions on `[a, b]` with values in the matrices
  let s' : C(Icc a b × Icc a b, MatrixAlgebra n) :=
    ⟨fun p ↦ of fun k l ↦ s k l (p.1, p.2), continuous_of fun k l ↦ (hs k l).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))⟩
  let f' : C(Icc a b, MatrixAlgebra n) :=
    ⟨fun p ↦ of fun k l ↦ f k l p, continuous_of fun k l ↦ (hf k l).comp continuous_subtypeVal⟩
  let g' : C(Icc a b, MatrixAlgebra n) :=
    ⟨fun p ↦ of fun k l ↦ g k l p, continuous_of fun k l ↦ (hg k l).comp continuous_subtypeVal⟩
  have h₁ : (1 - θ) * ‖f'‖ ≤ ‖g'‖ := by
    refine norm_solution_le (intervalMeasure a b) (k := s') (fun u w ↦ ?_) fun u ↦ ?_
    · rw [intervalMeasure_real_univ hab]
      rcases hab.eq_or_lt with hab' | hab'
      · rwa [sub_eq_zero.2 hab'.symm, zero_mul]
      · rw [← le_div_iff₀' (sub_pos.2 hab')]
        exact MatrixAlgebra.norm_le (div_nonneg hθ₀ (sub_pos.2 hab').le) fun k ↦
          (le_div_iff₀' (sub_pos.2 hab')).2 (hsθ u u.2 w w.2 k)
    · refine MatrixAlgebra.ext fun k l ↦ ?_
      rw [map_add]
      refine Eq.trans ?_ (h k l u u.2)
      refine congrArg (f k l u + ·) ?_
      refine (entry_integral_mul (s'.curry u) f' k l).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      exact integral_intervalMeasure fun w ↦ s k m (u, w) * f m l w
  calc (1 - θ) * ∑ l, ‖f k l u‖ ≤ (1 - θ) * ‖f'‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact (row_sum_le (f' ⟨u, hu⟩) k).trans (f'.norm_coe_le_norm ⟨u, hu⟩)
    _ ≤ ‖g'‖ := h₁
    _ ≤ C := (ContinuousMap.norm_le _ hC).2 fun v ↦ MatrixAlgebra.norm_le hC fun k ↦ hgC k v v.2

/-- Let `s` be as in `row_sum_le_of_solution`. If the right-hand side of the integral equation is
zero on `[a, b]`, then every continuous solution is zero on `[a, b]`. -/
theorem solution_eq_zero (hθ : θ < 1) {s : Fin n → Fin n → ℝ × ℝ → ℂ}
    (hs : ∀ k l, Continuous (s k l))
    (hsθ : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, ∀ k, (b - a) * ∑ l, ‖s k l (u, w)‖ ≤ θ)
    {f : Fin n → Fin n → ℝ → ℂ} (hf : ∀ k l, Continuous (f k l))
    (h : ∀ k l, ∀ u ∈ Icc a b, f k l u + ∑ m, ∫ w in Icc a b, s k m (u, w) * f m l w = 0)
    (k l : Fin n) {u : ℝ} (hu : u ∈ Icc a b) : f k l u = 0 := by
  have h₁ := row_sum_le_of_solution (C := 0) hθ hs hsθ hf (g := fun _ _ _ ↦ 0)
    (fun _ _ ↦ continuous_const) h (fun _ _ _ ↦ by simp) k hu
  have h₂ : ∑ l, ‖f k l u‖ ≤ 0 := nonpos_of_mul_nonpos_right h₁ (sub_pos.2 hθ)
  exact norm_le_zero_iff.1 ((Finset.single_le_sum (f := fun l ↦ ‖f k l u‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)).trans h₂)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The integral equation for the quasi-inverse.** Let `s` be a matrix of smooth kernels which
depend smoothly on a parameter `x`, with `(b - a) ∑ l, |s k l| ≤ θ < 1` on `[a, b] × [a, b]`. Then
there is a smooth matrix `t` with `t + s + s t = 0`, where the product is given by the integral over
`[a, b]`. -/
theorem exists_solution (hab : a ≤ b) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    {s : Fin n → Fin n → X × ℝ × ℝ → ℂ} (hs : ∀ k l, ContDiff ℝ ∞ (s k l))
    (hsθ : ∀ x, ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, ∀ k, (b - a) * ∑ l, ‖s k l (x, u, w)‖ ≤ θ) :
    ∃ t : Fin n → Fin n → X × ℝ × ℝ → ℂ, (∀ k l, ContDiff ℝ ∞ (t k l)) ∧
      ∀ k l x u v, t k l (x, u, v) + s k l (x, u, v) +
        ∑ m, ∫ w in Icc a b, s k m (x, u, w) * t m l (x, w, v) = 0 := by
  let j : C(Icc a b, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  -- the parameter is now the pair `(x, v)`
  let S (p : (X × ℝ) × ℝ × ℝ) : MatrixAlgebra n := of fun k l ↦ s k l (p.1.1, p.2)
  have hS : ContDiff ℝ ∞ S := contDiff_of fun k l ↦
    (hs k l).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  let φ (p : (X × ℝ) × ℝ) : MatrixAlgebra n := of fun k l ↦ -s k l (p.1.1, p.2, p.1.2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_of fun k l ↦
    ((hs k l).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))).neg
  obtain ⟨ψ, hψ, hψS⟩ := exists_contDiff_solution (intervalMeasure a b) j hS hφ hθ₀ hθ
    fun x u w ↦ by
      rw [intervalMeasure_real_univ hab]
      rcases hab.eq_or_lt with hab' | hab'
      · rwa [sub_eq_zero.2 hab'.symm, zero_mul]
      · rw [← le_div_iff₀' (sub_pos.2 hab')]
        exact MatrixAlgebra.norm_le (div_nonneg hθ₀ (sub_pos.2 hab').le) fun k ↦
          (le_div_iff₀' (sub_pos.2 hab')).2 (hsθ x.1 u u.2 w w.2 k)
  refine ⟨fun k l p ↦ entry k l (ψ ((p.1, p.2.2), p.2.1)), fun k l ↦ ?_, fun k l x u v ↦ ?_⟩
  · exact (entry k l).contDiff.comp (hψ.comp ((contDiff_fst.prodMk
      (contDiff_snd.comp contDiff_snd)).prodMk (contDiff_fst.comp contDiff_snd)))
  · have h₁ := congrArg (entry k l) (hψS (x, v) u)
    have h₂ : entry k l (∫ w, S ((x, v), u, j w) * ψ ((x, v), j w) ∂(intervalMeasure a b)) =
        ∑ m, ∫ w in Icc a b, s k m (x, u, w) * entry m l (ψ ((x, v), w)) := by
      refine (entry_integral_mul
        ⟨fun w ↦ S ((x, v), u, j w), by have := hS.continuous; fun_prop⟩
        ⟨fun w ↦ ψ ((x, v), j w), by have := hψ.continuous; fun_prop⟩ k l).trans
          (Finset.sum_congr rfl fun m _ ↦ ?_)
      exact integral_intervalMeasure fun w ↦ s k m (x, u, w) * entry m l (ψ ((x, v), w))
    rw [map_add, h₂] at h₁
    have h₃ : entry k l (φ ((x, v), u)) = -s k l (x, u, v) := rfl
    rw [h₃] at h₁
    rw [add_right_comm, h₁, neg_add_cancel]

omit [NormedSpace ℝ X] in
/-- Let `s` be a continuous matrix of kernels with a parameter `x`, and suppose that
`(b - a) ∑ l, |s k l (x, u, w)| ≤ θ < 1` for every `k`, for every `x` and for all `u` and `w` in
`[a, b]`. Let `t` be a continuous solution of the integral equation
`t(x, u, v) + s(x, u, v) + ∫ s(x, u, w) t(x, w, v) dw = 0` for all `x`, `u` and `v`, with the
integral over `[a, b]`. If `s(x₁, u, w) = s(x₂, u, w)` and `s(x₁, u, v₁) = s(x₂, u, v₂)` for all
real `u` and `w`, then `t(x₁, u, v₁) = t(x₂, u, v₂)` for all real `u`. -/
theorem solution_congr (hθ : θ < 1) {s t : Fin n → Fin n → X × ℝ × ℝ → ℂ}
    (hs : ∀ k l, Continuous (s k l)) (ht : ∀ k l, Continuous (t k l))
    (hsθ : ∀ x, ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, ∀ k, (b - a) * ∑ l, ‖s k l (x, u, w)‖ ≤ θ)
    (hst : ∀ k l x u v, t k l (x, u, v) + s k l (x, u, v) +
      ∑ m, ∫ w in Icc a b, s k m (x, u, w) * t m l (x, w, v) = 0) {x₁ x₂ : X} {v₁ v₂ : ℝ}
    (hx : ∀ k l u w, s k l (x₁, u, w) = s k l (x₂, u, w))
    (hv : ∀ k l u, s k l (x₁, u, v₁) = s k l (x₂, u, v₂)) (k l : Fin n) (u : ℝ) :
    t k l (x₁, u, v₁) = t k l (x₂, u, v₂) := by
  have hc (k l : Fin n) (x : X) (v : ℝ) : Continuous fun w ↦ t k l (x, w, v) := by
    have := ht k l
    fun_prop
  have hi (k m l : Fin n) (x : X) (u v : ℝ) :
      IntegrableOn (fun w ↦ s k m (x₁, u, w) * t m l (x, w, v)) (Icc a b) := by
    have h₁ := hs k m
    have h₂ := ht m l
    exact Continuous.integrableOn_Icc (by fun_prop)
  -- the two solutions agree on `[a, b]`
  have h₀ (k l : Fin n) {u : ℝ} (hu : u ∈ Icc a b) : t k l (x₁, u, v₁) = t k l (x₂, u, v₂) := by
    refine sub_eq_zero.1 (solution_eq_zero hθ (s := fun k l p ↦ s k l (x₁, p))
      (fun k l ↦ (hs k l).comp (continuous_const.prodMk continuous_id)) (hsθ x₁)
      (f := fun k l u ↦ t k l (x₁, u, v₁) - t k l (x₂, u, v₂))
      (fun k l ↦ (hc k l x₁ v₁).sub (hc k l x₂ v₂)) (fun k l u _ ↦ ?_) k l hu)
    have e₁ := hst k l x₁ u v₁
    have e₂ := hst k l x₂ u v₂
    rw [← hv k l u] at e₂
    simp only [← hx] at e₂
    have e₃ : ∑ m, ∫ w in Icc a b, s k m (x₁, u, w) * (t m l (x₁, w, v₁) - t m l (x₂, w, v₂)) =
        ∑ m, (∫ w in Icc a b, s k m (x₁, u, w) * t m l (x₁, w, v₁)) -
          ∑ m, ∫ w in Icc a b, s k m (x₁, u, w) * t m l (x₂, w, v₂) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← integral_sub (hi k m l x₁ u v₁) (hi k m l x₂ u v₂)]
      simp only [mul_sub]
    rw [e₃]
    linear_combination e₁ - e₂
  -- hence everywhere
  have e₁ := hst k l x₁ u v₁
  have e₂ := hst k l x₂ u v₂
  have h₃ : ∑ m, ∫ w in Icc a b, s k m (x₁, u, w) * t m l (x₁, w, v₁) =
      ∑ m, ∫ w in Icc a b, s k m (x₂, u, w) * t m l (x₂, w, v₂) :=
    Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun measurableSet_Icc fun w hw ↦ by
      simp only [hx, h₀ m l hw]
  rw [h₃, hv] at e₁
  linear_combination e₁ - e₂

end Equation

end KernelKZero
