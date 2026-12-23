import Hopf.TubeCoefficients
import Hopf.TubeTaylor

/-!
# The unreduced Taylor remainder on a closed inner tube
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {a b k : Scalar E} {s : Section E} {r d : ℝ}

namespace BundleChart

def originalError (c : BundleChart B V E) (F : Family E) (a b k : Scalar E)
    (p : (B × V) × ℝ) : ℝ :=
  c.value F ((p.1.1,p.2),p.1.2) -
    (c.value F ((p.1.1,0),p.1.2) + p.2^2 * c.scalar a p.1 +
      p.2^3 * c.scalar b p.1 + p.2^4 * c.scalar k p.1)

end BundleChart

/-- This also controls mixed base and fiber derivatives of the original remainder. -/
theorem Minimizer.original_bounds [FiniteDimensional ℝ V]
    (h : Minimizer A r d s) (ht : TaylorData A a b k)
    (hc : c ∈ A.charts) {K : Set B} (hK : IsCompact K) (hsub : K ⊆ c.base.target) :
    BaseEstimate (c.originalError F a b k) 5
      (K ×ˢ Metric.closedBall (0 : V) (r/2)) (d/2) := by
  let S := K ×ˢ Metric.closedBall (0 : V) (r/2)
  let T := fun p : (B × V) × ℝ ↦ ((p.1.1,p.2),p.1.2)
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  have patch (p : B × V) (hp : p ∈ S) (t : ℝ) (he : |t| < d) :
      T (p,t) ∈ c.patch A.domain := by
    have hr := h.time.trans_le h.size
    have hv : ‖p.2‖ ≤ r/2 := by simpa [Metric.mem_closedBall] using hp.2
    refine ⟨hsub hp.1, h.tube _ he ?_⟩
    simpa [T] using hv.trans_lt (half_lt_self hr)
  refine taylor_base_bounds (a := c.scalar a) (b := c.scalar b) (c := c.scalar k)
    (f := c.value F ∘ T) (hK.prod (isCompact_closedBall _ _)) h.time ?_ ?_
  · intro p hp t ht
    exact (A.smooth c hc _ (patch p hp t ht)).comp (p,t) hT.contDiffAt
  · intro p hp
    have hq := (A.isOpen c hc).eventually_mem (patch p hp 0 (by simpa using h.time))
    constructor
    · filter_upwards [(hT.continuous.tendsto (p,0)).eventually hq] with q hm
      exact (A.smooth c hc _ hm).comp q hT.contDiffAt
    · have hi : Continuous (fun q : B × V ↦ T (q,0)) :=
        hT.continuous.comp (continuous_id.prodMk continuous_const)
      filter_upwards [(hi.tendsto p).eventually hq] with q hm
      exact ht.expansion (c.base.symm q.1) _ hm.2

end Hopf.Tube
