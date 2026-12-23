import Hopf.FlatPlane

/-!
# The Cheeger cometric at an arbitrary parameter

The same operator acts on all ambient vectors. Its restriction to the tangent space
is the cometric of (2.1). Positivity also gives a smooth local extension at time zero.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

def downMap (t : ℝ) (p : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ u + orbit p (t • orbitAdj p u)
    map_add' := by
      intro u v
      ext <;> simp [orbit, orbitAdj, cross, add3, smul_eq_mul] <;> ring
    map_smul' := by
      intro a u
      ext <;> simp [orbit, orbitAdj, cross, add3, smul_eq_mul] <;> ring }

def primal (t : ℝ) (p : E) : E →L[ℝ] E := (downMap t p).inverse

def euclidean : Form :=
  bundle dot6 dot6_comm dot6_add_right (fun u v a ↦ dot6_scale_right a u v)

/-- The induced metric in the Euclidean identification of cotangent and tangent vectors. -/
def metric (t : ℝ) (p : E) : Form := euclidean.comp (primal t p)

theorem downMap_apply (t : ℝ) (p u : E) :
    downMap t p u = u + orbit p (t • orbitAdj p u) := rfl

theorem metric_apply (t : ℝ) (p u v : E) : metric t p u v = dot6 (primal t p u) v := rfl

theorem downMap_pair (t : ℝ) (p u v : E) :
    dot6 (downMap t p u) v = dot6 u v + t * dot (orbitAdj p u) (orbitAdj p v) := by
  rw [dot6_comm, downMap_apply]
  change dot6 v (add6 u _) = _
  rw [dot6_add_right, dot6_comm v u, dot6_comm v, orbit_adjoint, dot_comm (t • _)]
  exact congrArg (_ + ·) (dot_scale_right t _ _ |>.trans (by rw [dot_comm]))

theorem downMap_pos {t : ℝ} (ht : 0 ≤ t) (p u : E) (hu : u ≠ 0) :
    0 < dot6 (downMap t p u) u := by
  rw [downMap_pair]
  exact add_pos_of_pos_of_nonneg (dot6_self_pos _ hu) (mul_nonneg ht (dot_self_nonneg _))

theorem downMap_invertible {t : ℝ} (ht : 0 ≤ t) (p : E) : (downMap t p).IsInvertible := by
  have inj : Function.Injective (downMap t p) := by
    intro u v e
    by_contra hn
    have h := downMap_pos ht p _ (sub_ne_zero.mpr hn)
    rw [map_sub, e, sub_self] at h
    simp [dot6, dot] at h
  let f := LinearEquiv.ofInjectiveOfFinrankEq (downMap t p).toLinearMap inj rfl
  exact ⟨f.toContinuousLinearEquiv, rfl⟩

theorem primal_down {t : ℝ} (ht : 0 ≤ t) (p u : E) :
    primal t p (downMap t p u) = u :=
  (downMap_invertible ht p).inverse_apply_self _

theorem down_primal {t : ℝ} (ht : 0 ≤ t) (p u : E) :
    downMap t p (primal t p u) = u :=
  ((downMap_invertible ht p).inverse_apply_eq.mp rfl).symm

theorem metric_down {t : ℝ} (ht : 0 ≤ t) (p u v : E) :
    metric t p (downMap t p u) v = dot6 u v := by
  rw [metric_apply, primal_down ht]

theorem metric_symm {t : ℝ} (ht : 0 ≤ t) (p : E) : Symmetric (metric t p) := by
  intro u v
  rw [metric_apply, metric_apply, dot6_comm (primal t p u)]
  conv_lhs => lhs; rw [← down_primal ht p v]
  conv_rhs => rhs; rw [← down_primal ht p u]
  rw [downMap_pair, dot6_comm _ (downMap _ _ _), downMap_pair, dot6_comm, dot_comm]

theorem metric_pos {t : ℝ} (ht : 0 ≤ t) (p : E) : Positive (metric t p) := by
  intro u hu
  have ne : primal t p u ≠ 0 := fun h ↦ hu (by rw [← down_primal ht p u, h, map_zero])
  have h := downMap_pos ht p _ ne
  rwa [down_primal ht, dot6_comm, ← metric_apply] at h

theorem down_tangent (t : ℝ) {p u : E} (hu : tangentAt p u) : tangentAt p (downMap t p u) := by
  have h := orbit_tangent p (t • orbitAdj p u)
  exact ⟨(dot_add_right _ _ _).trans (by rw [hu.1, h.1, add_zero]),
    (dot_add_right _ _ _).trans (by rw [hu.2, h.2, add_zero])⟩

theorem primal_tangent {t : ℝ} (ht : 0 ≤ t) {p u : E} (hu : tangentAt p u) :
    tangentAt p (primal t p u) := by
  have h := down_primal ht p u
  rw [downMap_apply] at h
  have ho := orbit_tangent p (t • orbitAdj p (primal t p u))
  have aux (x a b : Vec) : dot x (a + b) = dot x a + dot x b := dot_add_right _ _ _
  rw [← h] at hu
  exact ⟨by simpa only [Prod.fst_add, aux, ho.1, add_zero] using hu.1,
    by simpa only [Prod.snd_add, aux, ho.2, add_zero] using hu.2⟩

theorem metric_zero (p u v : E) : metric 0 p u v = dot6 u v := by
  have h : downMap 0 p u = u := by simp [downMap_apply, orbit, cross]
  simpa only [h] using metric_down (le_refl 0) p u v

section Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t : X → ℝ} {p u : X → E}

theorem smooth_moment (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y ↦ orbitAdj (p y) (u y)) x :=
  smooth_add3 (smooth_cross hp.fst hu.fst) (smooth_cross hp.snd hu.snd)

theorem smooth_downMap (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y ↦ downMap (t y) (p y)) x := by
  apply smooth_operator
  exact contDiffAt_snd.add (smooth_orbit hp.fst'
    (ht.fst'.smul (smooth_moment hp.fst' contDiffAt_snd)))

theorem smooth_primal (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x) (hx : 0 ≤ t x) :
    ContDiffAt ℝ ∞ (fun y ↦ primal (t y) (p y)) x :=
  (downMap_invertible hx _).contDiffAt_map_inverse.comp x (smooth_downMap ht hp)

theorem smooth_metric (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x) (hx : 0 ≤ t x) :
    ContDiffAt ℝ ∞ (fun y ↦ metric (t y) (p y)) x :=
  contDiffAt_const.clm_comp (smooth_primal ht hp hx)

end Smooth

end Hopf.Ambient.Cheeger.Parametric
