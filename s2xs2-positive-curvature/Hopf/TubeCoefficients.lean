import Hopf.TubeSection
import Hopf.TubeReduction

/-!
# The Taylor data in the given fibers and in local coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

abbrev Scalar {Z : Type} (E : Z → Type) := (z : Z) → E z → ℝ

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {a b k : Scalar E} {s : Section E} {r d : ℝ}

/-- All three coefficients are defined on the time-zero tube.
Only a bound on the value of the remainder is assumed on each time line. -/
structure TaylorData (A : TubeData B V E F) (a b k : Scalar E) : Prop where
  expansion : ∀ z w, (0,w) ∈ A.domain z → TimeExpansion (fun t ↦ F z t w) (a z w) (b z w) (k z w)
  second : ∀ z, a z 0 = 0
  third : ∀ z, b z 0 = 0

def displacement (F : Family E) (a : Scalar E) (z : Z) : E z :=
  response (F z 0) (a z)

def fourth (F : Family E) (a k : Scalar E) (z : Z) : ℝ :=
  coefficient (F z 0) (a z) (k z 0)

def reduced (F : Family E) (s : Section E) (z : Z) (t : ℝ) : ℝ := F z t (s z t)

namespace BundleChart

def scalar (c : BundleChart B V E) (a : Scalar E) (q : B × V) : ℝ :=
  a (c.base.symm q.1) (c.frame (c.base.symm q.1) q.2)

def components (c : BundleChart B V E) (v : ∀ z, E z) (x : B) : V :=
  (c.frame (c.base.symm x)).symm (v (c.base.symm x))

def minimum (c : BundleChart B V E) (F : Family E) (s : Section E) (p : B × ℝ) : ℝ :=
  reduced F s (c.base.symm p.1) p.2

end BundleChart

theorem TaylorData.chart_expansion (ht : TaylorData A a b k) (hc : c ∈ A.charts)
    {x : B} (hx : x ∈ c.base.target) :
    ∀ᶠ y in 𝓝 (x,(0 : V)), TimeExpansion (fun t ↦ c.value F ((y.1,t),y.2))
      (c.scalar a y) (c.scalar b y) (c.scalar k y) := by
  have hi : Continuous (fun q : B × V ↦ ((q.1,(0 : ℝ)),q.2)) := by fun_prop
  have he := (hi.tendsto (x,0)).eventually
    ((A.isOpen c hc).eventually_mem (A.patch_center hx))
  exact he.mono fun y hy ↦ ht.expansion (c.base.symm y.1) _ hy.2

namespace Minimizer

theorem chart_root (h : Minimizer A r d s) (c : BundleChart B V E) {p : B × ℝ}
    (ht : |p.2| < d) : RootIn r (fun w ↦ c.value F (p,w)) (c.motion s p) :=
  rootIn_isometry (c.frame (c.base.symm p.1)) (h.root _ _ ht)

theorem smooth_minimum (h : Minimizer A r d s) (hc : c ∈ A.charts)
    {x : B} (hx : x ∈ c.base.target) {t : ℝ} (ht : |t| < d) :
    ContDiffAt ℝ ∞ (c.minimum F s) (x,t) := by
  have hp : ((x,t),c.motion s (x,t)) ∈ c.patch A.domain := by
    refine ⟨hx,?_⟩
    rw [BundleChart.motion, (c.frame _).apply_symm_apply]
    exact h.tube _ ht (h.root _ _ ht).1
  have he : c.minimum F s = (fun p ↦ c.value F (p,c.motion s p)) :=
    funext fun p ↦ (c.value_motion F s p).symm
  rw [he]
  exact (A.smooth c hc _ hp).comp (x,t) (contDiffAt_id.prodMk (h.smooth c hc x hx t ht))

theorem initial_smooth (h : Minimizer A r d s) (z : Z) :
    ContDiffAt ℝ ∞ (F z 0) 0 := by
  have hr := h.time.trans_le h.size
  exact ((h.control z 0 (by simpa using hr)).2 0 (by simpa using hr)).1

end Minimizer

end Hopf.Tube
