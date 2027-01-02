module

public import KernelKZero.PartialMap
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral equations which depend smoothly on a parameter

Let `K` be a compact space with a finite measure `μ`, let `j : K → Q` be a continuous map to a
normed space, and let `V` be a complete normed algebra. Let `S(x, q, w)` and `φ(x, q)` be smooth
functions with values in `V`, where the parameter `x` varies in a normed space. If
`μ(K) ‖S(x, j u, j w)‖ ≤ θ` with `θ < 1`, then the integral equation

`ψ(x, q) + ∫ S(x, q, j w) ψ(x, j w) dμ(w) = φ(x, q)`

has a solution `ψ`, and `ψ` is smooth in both variables (`exists_contDiff_solution`). If `f` is a
continuous solution of the equation on `K` with the right-hand side `g`, then `(1 - θ) ‖f‖ ≤ ‖g‖` in
the maximum norm (`norm_solution_le`). So two continuous solutions are equal on `K`.

For the proof let `C(K, V)` be the Banach space of the continuous functions on `K`. For a smooth
function `F(x, q)` the map `x ↦ F(x, j ·)` to this space is smooth (`contDiff_partialMap`). So the
integral operator `T x` on `C(K, V)` with the kernel `S(x, j u, j w)` depends smoothly on `x`, and
so does the inverse of `1 + T x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace KernelKZero

section IntegralOperator

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]

theorem integrable_continuousMap {G : Type*} [NormedAddCommGroup G] (f : C(K, G)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral as a continuous linear map on the space of continuous functions with values in `G`.
The space `G` should be complete, because in mathlib the integral of a function with values in an
incomplete space is zero. -/
noncomputable def integralMap (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    C(K, G) →L[ℝ] G :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ w, f w ∂μ
      map_add' := fun f g ↦
        integral_add (integrable_continuousMap μ f) (integrable_continuousMap μ g)
      map_smul' := fun c f ↦ integral_smul c f } (μ.real univ) fun f ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := ‖f‖)
      (.of_forall f.norm_coe_le_norm)
    rwa [mul_comm] at h

theorem integralMap_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : C(K, G)) :
    integralMap μ G f = ∫ w, f w ∂μ := rfl

theorem norm_integralMap_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : C(K, G)) : ‖integralMap μ G f‖ ≤ μ.real univ * ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := ‖f‖)
    (.of_forall f.norm_coe_le_norm)
  rwa [mul_comm] at h

variable (V : Type*) [NormedRing V] [NormedAlgebra ℝ V]

/-- The integral operator `f ↦ ∫ k(·, w) f(w) dμ(w)` on the space of continuous functions, as a
continuous linear function of the kernel `k`. The algebra `V` should be complete, see `integralMap`.
-/
noncomputable def integralOperator : C(K × K, V) →L[ℝ] C(K, V) →L[ℝ] C(K, V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (k : C(K × K, V)) (f : C(K, V)) ↦
      (⟨fun u ↦ integralMap μ V (k.curry u * f), by fun_prop⟩ : C(K, V)))
      (fun k k' f ↦ ContinuousMap.ext fun u ↦ by
        have h : (k + k').curry u = k.curry u + k'.curry u := rfl
        simp only [ContinuousMap.coe_mk, add_apply, h, add_mul, map_add])
      (fun c k f ↦ ContinuousMap.ext fun u ↦ by
        have h : (c • k).curry u = c • k.curry u := rfl
        simp only [ContinuousMap.coe_mk, smul_apply, h, smul_mul_assoc, map_smul])
      (fun k f f' ↦ ContinuousMap.ext fun u ↦ by
        simp only [ContinuousMap.coe_mk, add_apply, mul_add, map_add])
      fun c k f ↦ ContinuousMap.ext fun u ↦ by
        simp only [ContinuousMap.coe_mk, smul_apply, mul_smul_comm, map_smul])
    (μ.real univ) fun k f ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro u
    refine (norm_integralMap_apply_le μ _).trans ?_
    rw [mul_assoc]
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun w ↦ k.norm_coe_le_norm (u, w)

variable {V}

theorem integralOperator_apply (k : C(K × K, V)) (f : C(K, V)) (u : K) :
    integralOperator μ V k f u = ∫ w, k (u, w) * f w ∂μ := rfl

theorem norm_integralOperator_le {k : C(K × K, V)} {θ : ℝ} (hθ : 0 ≤ θ)
    (hk : ∀ u w, μ.real univ * ‖k (u, w)‖ ≤ θ) : ‖integralOperator μ V k‖ ≤ θ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hθ fun f ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro u
  refine (norm_integralMap_apply_le μ (k.curry u * f)).trans ?_
  have h : μ.real univ * ‖k.curry u‖ ≤ θ := by
    rcases (measureReal_nonneg (μ := μ) (s := univ)).eq_or_lt with h₀ | h₀
    · rw [← h₀, zero_mul]
      exact hθ
    · rw [← le_div_iff₀' h₀, ContinuousMap.norm_le _ (by positivity)]
      exact fun w ↦ (le_div_iff₀' h₀).2 (hk u w)
  calc μ.real univ * ‖k.curry u * f‖ ≤ μ.real univ * (‖k.curry u‖ * ‖f‖) := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ θ * ‖f‖ := by
        rw [← mul_assoc]
        gcongr

/-- A bound for the continuous solutions of the integral equation on `K`. -/
theorem norm_solution_le {k : C(K × K, V)} {θ : ℝ}
    (hk : ∀ u w, μ.real univ * ‖k (u, w)‖ ≤ θ) {f g : C(K, V)}
    (h : ∀ u, f u + ∫ w, k (u, w) * f w ∂μ = g u) : (1 - θ) * ‖f‖ ≤ ‖g‖ := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨u₀⟩⟩
  · have h₀ : f = 0 := ContinuousMap.ext fun u ↦ isEmptyElim u
    rw [h₀, norm_zero, mul_zero]
    exact norm_nonneg g
  have hθ₀ : 0 ≤ θ := (by positivity : 0 ≤ μ.real univ * ‖k (u₀, u₀)‖).trans (hk u₀ u₀)
  have h₁ : f = g - integralOperator μ V k f := by
    ext u
    rw [sub_apply, integralOperator_apply, ← h u, add_sub_cancel_right]
  have h₂ : ‖f‖ ≤ ‖g‖ + θ * ‖f‖ := by
    calc ‖f‖ = ‖g - integralOperator μ V k f‖ := congrArg _ h₁
      _ ≤ ‖g‖ + ‖integralOperator μ V k f‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + θ * ‖f‖ := by
          gcongr
          exact (integralOperator μ V k).le_of_opNorm_le (norm_integralOperator_le μ hθ₀ hk) f
  linarith

end IntegralOperator

section Solution

/-- Let `T x` be bounded operators of norm less than `1` on a Banach space and `φ x` vectors, which
depend smoothly on `x`. Then the solution `f x` of `f x + T x (f x) = φ x` depends smoothly on `x`.
-/
theorem exists_contDiff_add_apply_eq {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : X → E →L[ℝ] E}
    (hT : ContDiff ℝ ∞ T) (hT₁ : ∀ x, ‖T x‖ < 1) {φ : X → E} (hφ : ContDiff ℝ ∞ φ) :
    ∃ f : X → E, ContDiff ℝ ∞ f ∧ ∀ x, f x + T x (f x) = φ x := by
  have hunit (x : X) : IsUnit (1 + T x) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -T x) (by rw [norm_neg]; exact hT₁ x)
    rwa [sub_neg_eq_add] at h
  refine ⟨fun x ↦ Ring.inverse (1 + T x) (φ x), ContDiff.clm_apply (contDiff_iff_contDiffAt.2
    fun x ↦ ?_) hφ, fun x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hunit x
    have h := contDiffAt_ringInverse (n := ∞) ℝ y
    rw [hy] at h
    exact h.comp x (contDiff_const.add hT).contDiffAt
  · exact congrArg (fun A : E →L[ℝ] E ↦ A (φ x)) (Ring.mul_inverse_cancel _ (hunit x))

universe u

variable {X V : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
variable {Q : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]

/-- **Integral equations with a smooth parameter.** Let `S(x, q, w)` and `φ(x, q)` be smooth
functions with values in a complete normed algebra, and let `μ(K) ‖S(x, j u, j w)‖ ≤ θ < 1` for all
points `u` and `w` of the compact space `K`. Then the equation
`ψ(x, q) + ∫ S(x, q, j w) ψ(x, j w) dμ(w) = φ(x, q)` has a smooth solution `ψ`. -/
theorem exists_contDiff_solution (j : C(K, Q)) {S : X × Q × Q → V} (hS : ContDiff ℝ ∞ S)
    {φ : X × Q → V} (hφ : ContDiff ℝ ∞ φ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hSθ : ∀ x u w, μ.real univ * ‖S (x, j u, j w)‖ ≤ θ) :
    ∃ ψ : X × Q → V, ContDiff ℝ ∞ ψ ∧
      ∀ x q, ψ (x, q) + ∫ w, S (x, q, j w) * ψ (x, j w) ∂μ = φ (x, q) := by
  -- the integral operators and the right-hand sides in the Banach space `C(K, V)`
  let T (x : X) : C(K, V) →L[ℝ] C(K, V) :=
    integralOperator μ V (partialMap S hS.continuous (j.prodMap j) x)
  have hT : ContDiff ℝ ∞ T := by
    have h : ContDiff ℝ ∞ fun k : C(K × K, V) ↦ integralOperator μ V k :=
      ContinuousLinearMap.contDiff _
    exact h.comp (contDiff_partialMap hS (j.prodMap j))
  have hTx (x : X) : ‖T x‖ < 1 :=
    (norm_integralOperator_le μ hθ₀ fun u w ↦ hSθ x u w).trans_lt hθ
  -- the solution on `K`
  obtain ⟨f, hf, hfT'⟩ := exists_contDiff_add_apply_eq hT hTx (contDiff_partialMap hφ j)
  have hfT (x : X) (u : K) : f x u + ∫ w, S (x, j u, j w) * f x w ∂μ = φ (x, j u) :=
    congrArg (fun g : C(K, V) ↦ g u) (hfT' x)
  -- the solution for all `q`
  let S' (p : (X × Q) × Q) : V := S (p.1.1, p.1.2, p.2)
  have hS' : ContDiff ℝ ∞ S' :=
    hS.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  refine ⟨fun p ↦ φ p - integralMap μ V (partialMap S' hS'.continuous j p * f p.1), ?_,
    fun x q ↦ ?_⟩
  · have h : ContDiff ℝ ∞ fun g : C(K, V) ↦ integralMap μ V g := ContinuousLinearMap.contDiff _
    exact hφ.sub (h.comp ((contDiff_partialMap hS' j).mul (hf.comp contDiff_fst)))
  · have h (u : K) : φ (x, j u) - integralMap μ V (partialMap S' hS'.continuous j (x, j u) * f x) =
        f x u := by
      rw [← hfT x u, integralMap_apply]
      exact add_sub_cancel_right _ _
    simp only [h]
    exact sub_add_cancel _ _

end Solution

end KernelKZero
