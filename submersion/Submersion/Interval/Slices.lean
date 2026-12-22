module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smoothness in the parameter with the compact sup norm

A smooth function on an open product determines a norm-smooth family of
continuous functions on every compact subset of the first factor. The
remainder estimate below is uniform in the evaluation point.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric Asymptotics
open scoped ContDiff

namespace Submersion.Interval

variable {P V K : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K] [CompactSpace K]
  {Y : Set P} {I : Set ℝ}

/-- Apply a continuous family of linear maps to a common vector. -/
def applyFamily : C(K, P →L[ℝ] V) →L[ℝ] P →L[ℝ] C(K, V) :=
  let L : C(K, P →L[ℝ] V) →ₗ[ℝ] P →ₗ[ℝ] C(K, V) :=
    { toFun := fun A ↦
        { toFun := fun v ↦ ⟨fun t ↦ A t v, A.continuous.clm_apply continuous_const⟩
          map_add' := fun u v ↦ ContinuousMap.ext fun t ↦ map_add (A t) u v
          map_smul' := fun c v ↦ ContinuousMap.ext fun t ↦ map_smul (A t) c v }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl }
  LinearMap.mkContinuous₂ (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
      (E := C(K, P →L[ℝ] V)) (F := P) (G := C(K, V)) L 1 fun A v ↦ by
    apply (ContinuousMap.norm_le (L A v) (by positivity)).mpr
    rw [one_mul]
    intro t
    exact ((A t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg _))

theorem family_derivative (yo : IsOpen Y) {F : P → C(K, V)}
    {D : P → C(K, P →L[ℝ] V)} (cd : ContinuousOn D Y)
    (h : ∀ y ∈ Y, ∀ t : K, HasFDerivAt (fun z ↦ F z t) (D y t) y)
    (y : P) (hy : y ∈ Y) : HasFDerivAt F (applyFamily (D y)) y := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε he
  obtain ⟨δ, hd, inside⟩ := Metric.mem_nhds_iff.mp (inter_mem (yo.mem_nhds hy)
    ((cd.continuousAt (yo.mem_nhds hy)).preimage_mem_nhds (ball_mem_nhds (D y) he)))
  filter_upwards [ball_mem_nhds y hd] with z hz
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro t
  let g (x : P) := F x t - D y t x
  have dg (x) (hx : x ∈ ball y δ) : HasFDerivAt g (D x t - D y t) x :=
    (h x (inside hx).1 t).fun_sub (D y t).hasFDerivAt
  have le (x) (hx : x ∈ ball y δ) : ‖fderiv ℝ g x‖ ≤ ε := by
    rw [(dg x hx).fderiv]
    have near : D x ∈ ball (D y) ε := (inside hx).2
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist t).trans (mem_ball.mp near).le
  have est := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (dg x hx).differentiableAt) le (mem_ball_self hd) hz
  change ‖F z t - F y t - D y t (z-y)‖ ≤ _
  rw [map_sub, sub_sub_sub_comm]
  exact est

omit [NormedSpace ℝ P] [NormedSpace ℝ V] [CompactSpace K] in
private theorem continuous_slices {u : ℝ × P → V} (s : ContinuousOn u (I ×ˢ Y))
    {p : K → ℝ} (cp : Continuous p) (hp : ∀ t, p t ∈ I) :
    ∃ F : P → C(K, V), ContinuousOn F Y ∧ ∀ y ∈ Y, ∀ t, F y t = u (p t, y) := by
  classical
  let f : C(Y × K, V) := ⟨fun z ↦ u (p z.2, z.1), s.comp_continuous
    ((cp.comp continuous_snd).prodMk (continuous_subtypeVal.comp continuous_fst))
    (fun z ↦ ⟨hp _, z.1.2⟩)⟩
  let F (y : P) : C(K, V) := if hy : y ∈ Y then f.curry ⟨y,hy⟩ else 0
  refine ⟨F, ?_, fun y hy t ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : Y.domRestrict F = f.curry := by
      funext y
      exact dite_eq_left y.2
    rw [e]
    exact f.curry.continuous
  · simp only [F, dite_eq_left hy]
    rfl

theorem smooth_slices (op : IsOpen I) (yo : IsOpen Y)
    {u : ℝ × P → V} (s : ContDiffOn ℝ ∞ u (I ×ˢ Y))
    {p : K → ℝ} (cp : Continuous p) (hp : ∀ t, p t ∈ I) :
    ∃ F : P → C(K, V), ContDiffOn ℝ ∞ F Y ∧ ∀ y ∈ Y, ∀ t, F y t = u (p t, y) := by
  obtain ⟨F, c, eq⟩ := continuous_slices s.continuousOn cp hp
  refine ⟨F, contDiffOn_infty.mpr ?_, eq⟩
  intro n
  induction n generalizing V with
  | zero => simpa using c
  | succ n ih =>
    let d (z) := (fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ ℝ P)
    have sd : ContDiffOn ℝ ∞ d (I ×ˢ Y) :=
      (s.fderiv_of_isOpen (op.prod yo) (by simp)).clm_comp contDiffOn_const
    obtain ⟨D, cd, val⟩ := continuous_slices sd.continuousOn cp hp
    have hd (y : P) (hy : y ∈ Y) : HasFDerivAt F (applyFamily (D y)) y := by
      refine family_derivative yo cd ?_ y hy
      intro z hz t
      have atz := (s.contDiffAt ((op.prod yo).mem_nhds
        (show (p t, z) ∈ I ×ˢ Y from ⟨hp t, hz⟩))).differentiableAt (by simp)
      rw [val z hz t]
      apply (atz.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (p t) z)).congr_of_eventuallyEq
      exact (yo.eventually_mem hz).mono fun w hw ↦ eq w hw t
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen yo]
    refine ⟨fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have linear := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K, P →L[ℝ] V))
      (F := P →L[ℝ] C(K, V)) (n := (n : WithTop ℕ∞)) applyFamily
    exact (linear.comp_contDiffOn (ih sd D cd val)).congr fun y hy ↦ (hd y hy).fderiv

end Submersion.Interval
