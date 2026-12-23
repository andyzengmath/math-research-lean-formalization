import Hopf.TubeExistence

/-!
# The minimizing section on a fixed tube
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}

variable {r d : ℝ} {s : Section E}

structure Minimizer (A : TubeData B V E F) (r d : ℝ) (s : Section E) : Prop where
  time : 0 < d
  size : d ≤ r
  control : ∀ z, A.Controlled r z
  root : ∀ z t, |t| < d → RootIn r (F z t) (s z t)
  center : ∀ z, s z 0 = 0
  smooth : ∀ c ∈ A.charts, ∀ y ∈ c.base.target, ∀ t : ℝ, |t| < d →
    ContDiffAt ℝ ∞ (c.motion s) (y,t)

namespace Minimizer

theorem tube (h : Minimizer A r d s) (z : Z) {t : ℝ} (ht : |t| < d)
    {w : E z} (hw : ‖w‖ < r) : (t,w) ∈ A.domain z :=
  (h.control z t (ht.trans_le h.size)).1 w hw

theorem unique (h : Minimizer A r d s) (z : Z) {t : ℝ} (ht : |t| < d)
    {w : E z} (hw : RootIn r (F z t) w) : w = s z t :=
  root_unique (h.time.trans_le h.size) (h.control z t (ht.trans_le h.size)).2 hw (h.root z t ht)

/-- The quadratic lower bound of Lemma 2.2, in the actual fiber norm. -/
theorem growth (h : Minimizer A r d s) (z : Z) {t : ℝ} (ht : |t| < d)
    {w : E z} (hw : ‖w‖ < r) :
    F z t (s z t) + r * ‖w - s z t‖ ^ 2 ≤ F z t w :=
  quadratic_growth (h.control z t (ht.trans_le h.size)).2 (h.root z t ht) hw

end Minimizer

namespace TubeData

variable [CompleteSpace B] [FiniteDimensional ℝ V]

theorem smooth_motion (hc : c ∈ A.charts) (hd : 0 < d) (he : d ≤ r)
    (h : ∀ z, A.Controlled r z)
    (hs : ∀ z t, |t| < d → RootIn r (F z t) (s z t))
    {y : B} (hy : y ∈ c.base.target) {t : ℝ} (ht : |t| < d) :
    ContDiffAt ℝ ∞ (c.motion s) (y,t) := by
  have hp : ((y,t),c.motion s (y,t)) ∈ c.patch A.domain := by
    refine ⟨hy,?_⟩
    rw [BundleChart.motion, (c.frame _).apply_symm_apply]
    exact (h _ t (ht.trans_le he)).1 _ (hs _ t ht).1
  apply smooth_root (r := r) (A.smooth c hc _ hp) (hd.trans_le he)
  have ho : ∀ᶠ q : B × ℝ in 𝓝 (y,t), |q.2| < d :=
    (continuous_snd.abs.continuousAt (x := (y,t))).eventually (Iio_mem_nhds ht)
  filter_upwards [ho] with q hq
  let z := c.base.symm q.1
  exact ⟨strongBall_isometry (c.frame z) (h z q.2 (hq.trans_le he)).2,
    rootIn_isometry (c.frame z) (hs z q.2 hq)⟩

/-- Construct the section first as a choice in each fiber. Uniform convexity
identifies these choices with the smooth implicit branch in every chart. -/
theorem minimizing_section [CompactSpace Z] (A : TubeData B V E F) :
    ∃ (r d : ℝ) (s : Section E), Minimizer A r d s := by
  obtain ⟨r,hr,h⟩ := A.uniform_control
  obtain ⟨a,ha,e⟩ := A.uniform_roots hr
  let d := min r a
  have hd : 0 < d := lt_min hr ha
  have hh (z : Z) (t : ℝ) : ∃ w, |t| < d → RootIn r (F z t) w := by
    by_cases ht : |t| < d
    · obtain ⟨w,hw⟩ := e z t (lt_min_iff.mp ht).2
      exact ⟨w,fun _ ↦ hw⟩
    exact ⟨0,fun ht' ↦ (ht ht').elim⟩
  let s : Section E := fun z t ↦ (hh z t).choose
  have hs : ∀ z t, |t| < d → RootIn r (F z t) (s z t) := fun z t ↦ (hh z t).choose_spec
  have he : d ≤ r := min_le_left _ _
  refine ⟨r,d,s,hd,he,h,hs,?_,fun c hc _ hy _ ht ↦ smooth_motion hc hd he h hs hy ht⟩
  intro z
  have hz : |(0 : ℝ)| < d := by simpa using hd
  exact root_unique hr (h z 0 (hz.trans_le he)).2 (hs z 0 hz) (A.center_root hr z)

end TubeData

end Hopf.Tube
