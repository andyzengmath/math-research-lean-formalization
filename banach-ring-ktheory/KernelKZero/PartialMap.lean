module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth maps to a space of continuous functions

Let `X` and `Q` be normed spaces, and let `j : K → Q` be a continuous map from a compact space `K`.
If `F(x, q)` is a smooth function on `X × Q` with values in a normed space `G`, then `x ↦ F(x, j ·)`
is a smooth map from `X` to the space `C(K, G)` of the continuous functions on `K` with the maximum
norm (`contDiff_partialMap`). Its derivative at `x` is the map `h ↦ ∂F/∂x (x, j ·) h`
(`hasFDerivAt_partialMap`).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace KernelKZero

universe u

variable {X : Type u} [NormedAddCommGroup X] {Q : Type*} [NormedAddCommGroup Q]
variable {G : Type u} [NormedAddCommGroup G] {K : Type*} [TopologicalSpace K]

/-- For a continuous function `F` on `X × Q` and a continuous map `j : K → Q`, the continuous
function `k ↦ F (x, j k)` on `K`. -/
def partialMap (F : X × Q → G) (hF : Continuous F) (j : C(K, Q)) (x : X) : C(K, G) :=
  ⟨fun k ↦ F (x, j k), by fun_prop⟩

theorem partialMap_apply (F : X × Q → G) (hF : Continuous F) (j : C(K, Q)) (x : X) (k : K) :
    partialMap F hF j x k = F (x, j k) := rfl

theorem continuous_partialMap (F : X × Q → G) (hF : Continuous F) (j : C(K, Q)) :
    Continuous (partialMap F hF j) :=
  (ContinuousMap.curry ⟨fun p : X × K ↦ F (p.1, j p.2), by fun_prop⟩).continuous

variable [NormedSpace ℝ X] [NormedSpace ℝ Q] [NormedSpace ℝ G] [CompactSpace K]

variable (X G K) in
/-- The continuous linear map which sends a continuous function `φ` on `K` with values in the space
of continuous linear maps from `X` to `G` to the linear map `h ↦ (k ↦ φ k h)`. -/
noncomputable def swapEval : C(K, X →L[ℝ] G) →L[ℝ] X →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (φ : C(K, X →L[ℝ] G)) (h : X) ↦ (⟨fun k ↦ φ k h, by fun_prop⟩ : C(K, G)))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun φ h h' ↦ ContinuousMap.ext fun k ↦ map_add (φ k) h h')
      fun c φ h ↦ ContinuousMap.ext fun k ↦ map_smul (φ k) c h) 1 fun φ h ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    exact fun k ↦ ((φ k).le_opNorm h).trans (by gcongr; exact φ.norm_coe_le_norm k)

theorem swapEval_apply (φ : C(K, X →L[ℝ] G)) (h : X) (k : K) : swapEval X G K φ h k = φ k h := rfl

/-- The derivative of a differentiable function on `X × Q` with respect to the first variable. -/
noncomputable def fstDeriv (F : X × Q → G) (p : X × Q) : X →L[ℝ] G :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X Q)

theorem contDiff_fstDeriv {F : X × Q → G} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fstDeriv F) :=
  (hF.fderiv_right (by simp)).clm_comp contDiff_const

theorem hasFDerivAt_partialMap {F : X × Q → G} (hF : ContDiff ℝ ∞ F) (j : C(K, Q)) (x : X) :
    HasFDerivAt (partialMap F hF.continuous j)
      (swapEval X G K (partialMap (fstDeriv F) (contDiff_fstDeriv hF).continuous j x)) x := by
  set D := partialMap (fstDeriv F) (contDiff_fstDeriv hF).continuous j
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hD⟩ := Metric.continuous_iff.1
    (continuous_partialMap (fstDeriv F) (contDiff_fstDeriv hF).continuous j) x c hc
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro k
  have h₁ (z : X) : HasFDerivAt (fun z ↦ F (z, j k)) (D z k) z := by
    have h₂ : HasFDerivAt (fun z : X ↦ (z, j k)) (ContinuousLinearMap.inl ℝ X Q) z :=
      hasFDerivAt_prodMk_left z (j k)
    exact ((hF.differentiable (by simp)) (z, j k)).hasFDerivAt.comp z h₂
  refine (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun z ↦ F (z, j k))
    (f' := fun z ↦ D z k) (φ := D x k) (fun z _ ↦ (h₁ z).hasFDerivWithinAt) (fun z hz ↦ ?_)
    (Metric.mem_ball_self hδ) hy
  rw [← sub_apply]
  exact ((D z - D x).norm_coe_le_norm k).trans ((dist_eq_norm _ _).symm.trans_le (hD z hz).le)

/-- If `F` is smooth on `X × Q` and `K` is compact, then `x ↦ F(x, j ·)` is a smooth map from `X` to
the normed space of the continuous functions on `K`. -/
theorem contDiff_partialMap {F : X × Q → G} (hF : ContDiff ℝ ∞ F) (j : C(K, Q)) :
    ContDiff ℝ ∞ (partialMap F hF.continuous j) := by
  have h (m : ℕ) : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : X × Q → G}
      (hF : ContDiff ℝ ∞ F), ContDiff ℝ m (partialMap F hF.continuous j) := by
    induction m with
    | zero => exact fun hF ↦ contDiff_zero.2 (continuous_partialMap _ hF.continuous j)
    | succ m ih =>
      intro G _ _ F hF
      have h : ContDiff ℝ m (swapEval X G K) := ContinuousLinearMap.contDiff _
      exact contDiff_succ_iff_hasFDerivAt.2
        ⟨_, h.comp (ih (contDiff_fstDeriv hF)), hasFDerivAt_partialMap hF j⟩
  exact contDiff_infty.2 fun m ↦ h m hF

end KernelKZero
