module

public import GlobalResolutions.OrderedVolume
public import GlobalResolutions.NormalSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Differentiating a kernel integral

Only the external variable is differentiated. The integrand may be
piecewise defined in the integration variables. All estimates are for
almost every point in the entire product of ordered times and cube.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Set E} {N d : ℕ}

abbrev measure (N d : ℕ) : Measure (Times N × Times d) := volume.restrict (domain N d)

/-- An integrand with smooth external parameters on a fixed domain.
The exceptional set in the time and cube variables is independent of x. -/
structure Word (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (N d : ℕ) where
  value : E → Times N × Times d → F
  smooth : ∀ᵐ t ∂measure N d, ContDiffOn ℝ ∞ (fun x => value x t) U
  measurable : ∀ x ∈ U, ∀ m : ℕ, AEStronglyMeasurable
    (fun t => iteratedFDeriv ℝ m (fun y => value y t) x) (measure N d)

namespace Word

variable (w : Word U F N d)

def integral (x : E) := ∫ t, w.value x t ∂measure N d

def Bounded (K : Set E) (m : ℕ) (C : ℝ) : Prop :=
  ∀ᵐ t ∂measure N d, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fun y => w.value y t) x‖ ≤ C

/-- Taylor coefficients of the integral on any open region with uniform bounds. -/
theorem taylor {V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    (h : ∀ m, ∃ C, w.Bounded V m C) :
    HasFTaylorSeriesUpToOn ∞ w.integral
      (fun x m => ∫ t, iteratedFDeriv ℝ m (fun y => w.value y t) x ∂measure N d) V := by
  choose C hC using h
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (F := w.value) (μ := measure N d) (bound := fun m _ => C m)
    (p := fun x t m => iteratedFDeriv ℝ m (fun y => w.value y t) x) hV ?_ ?_ ?_ ?_
  · exact fun x hx m _ => w.measurable x (hVU hx) m
  · have hb := ae_all_iff.mpr (fun m => hC m)
    filter_upwards [hb] with t ht
    exact fun x hx m _ => ht m x hx
  · exact fun _ _ => integrableOn_const (finite_volume N d).ne
  · filter_upwards [w.smooth] with t ht
    refine ((ht.mono hVU).ftaylorSeriesWithin hV.uniqueDiffOn).congr_series ?_
    exact fun m _ => iteratedFDerivWithin_of_isOpen m hV

def LocalBounds : Prop := ∀ K ⊆ U, IsCompact K → ∀ m, ∃ C, w.Bounded K m C

variable [FiniteDimensional ℝ E]

theorem differentiate (hU : IsOpen U) (h : w.LocalBounds) :
    ContDiffOn ℝ ∞ w.integral U ∧
    ∀ (m : ℕ) x, x ∈ U → iteratedFDeriv ℝ m w.integral x =
      ∫ t, iteratedFDeriv ℝ m (fun y => w.value y t) x ∂measure N d := by
  have localSeries (x : E) (hx : x ∈ U) : ∃ V, IsOpen V ∧ x ∈ V ∧
      HasFTaylorSeriesUpToOn ∞ w.integral
        (fun z m => ∫ t, iteratedFDeriv ℝ m (fun y => w.value y t) z ∂measure N d) V := by
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
      w.taylor Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub) ?_⟩
    intro m
    obtain ⟨C, hC⟩ := h _ hsub (isCompact_closedBall _ _) m
    exact ⟨C, hC.mono fun t ht y hy => ht y (Metric.ball_subset_closedBall hy)⟩
  constructor
  · intro x hx
    obtain ⟨V, hV, hxV, hT⟩ := localSeries x hx
    exact (hT.contDiffOn.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  · intro m x hx
    obtain ⟨V, hV, hxV, hT⟩ := localSeries x hx
    exact ((hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) (by simp) hV.uniqueDiffOn hxV).trans
      (iteratedFDerivWithin_of_isOpen m hV hxV)).symm

theorem derivative_estimate (hU : IsOpen U) (h : w.LocalBounds) {K : Set E}
    (hKU : K ⊆ U) {m : ℕ} {C : ℝ} (bound : w.Bounded K m C) {x : E} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ m w.integral x‖ ≤ C / N.factorial := by
  rw [(w.differentiate hU h).2 m x (hKU hx)]
  exact norm_integral (bound.mono fun _ ht => ht x hx)

end Word

end GlobalResolutions.Kernel
