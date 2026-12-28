module

public import Resolution.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Division by a coordinate and extension by cutoffs

A smooth function that vanishes on `t = 0` is `t` times a smooth function, and a function smooth
near a point agrees near that point with a globally smooth function.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Resolution

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- Hadamard's lemma in one distinguished variable with parameters. -/
theorem exists_smooth_div {N : X × ℝ → F} (hN : ContDiff ℝ ∞ N) (zero : ∀ x, N (x, 0) = 0) :
    ∃ M : X × ℝ → F, ContDiff ℝ ∞ M ∧ ∀ x t, N (x, t) = t • M (x, t) := by
  let D : (X × ℝ) × ℝ → F := fun z ↦ fderiv ℝ N (z.1.1, z.2 * z.1.2) (0, 1)
  have sD : ContDiff ℝ ∞ D := by
    have sq : ContDiff ℝ ∞ fun z : (X × ℝ) × ℝ ↦ (z.1.1, z.2 * z.1.2) := by fun_prop
    exact ((hN.fderiv_right (m := ∞) le_rfl).comp sq).clm_apply contDiff_const
  refine ⟨fun p ↦ ∫ σ in (0 : ℝ)..1, D (p, σ), sD.parametric_intervalIntegral, fun x t ↦ ?_⟩
  have der (σ : ℝ) : HasDerivAt (fun σ : ℝ ↦ N (x, σ * t)) (t • D ((x, t), σ)) σ := by
    have line : HasDerivAt (fun σ : ℝ ↦ (x, σ * t)) ((0 : X), t) σ :=
      (hasDerivAt_const σ x).prodMk (by simpa using (hasDerivAt_id σ).mul_const t)
    have comp := ((hN.differentiable (by simp)) (x, σ * t)).hasFDerivAt.comp_hasDerivAt σ line
    have split : ((0 : X), t) = t • ((0 : X), (1 : ℝ)) := by simp
    rw [split, map_smul] at comp
    exact comp
  have cont : Continuous fun σ : ℝ ↦ t • D ((x, t), σ) :=
    (sD.continuous.comp (by fun_prop)).const_smul t
  rw [← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ der σ) (cont.intervalIntegrable 0 1)]
  simp [zero]

omit [CompleteSpace F] in
/-- A smooth cutoff supported in a neighborhood of a point. -/
theorem exists_cutoff [FiniteDimensional ℝ X] {U : Set X} {p : X} (hU : U ∈ 𝓝 p) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 p, χ x = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨r, pos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let χ : ContDiffBump p := ⟨r / 2, r, half_pos pos, half_lt_self pos⟩
  exact ⟨χ, χ.contDiff, χ.eventuallyEq_one, χ.tsupport_eq.trans_subset sub⟩

omit [CompleteSpace F] in
/-- Multiplying by a cutoff extends a function smooth on an open set by zero. -/
theorem contDiff_cutoff_smul {U : Set X} (op : IsOpen U) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (supp : tsupport χ ⊆ U) {f : X → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun x ↦ χ x • f x := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (op.mem_nhds hx))
  · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (supp h)] with y hy
    simp [hy]

omit [CompleteSpace F] in
/-- A function smooth near a point agrees near it with a globally smooth function. -/
theorem SmoothNear.exists_contDiff [FiniteDimensional ℝ X] {f : X → F} {p : X}
    (h : SmoothNear f p) : ∃ g : X → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨U, op, hp, hf⟩ := h.exists_isOpen
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (op.mem_nhds hp)
  exact ⟨_, contDiff_cutoff_smul op sχ supp hf, one.mono fun x hx ↦ by simp [hx]⟩

end Resolution
