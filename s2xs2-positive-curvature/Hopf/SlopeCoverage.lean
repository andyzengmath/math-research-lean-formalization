import Hopf.GraphResponse
import Hopf.AreaRank

/-!
# Coverage by the four-slope graph chart

Angular projection is invertible near a frame spanning the tangent plane of the torus.
Inverting it normalizes the angular components to the difference and sum columns.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Slope Filter
open scoped Topology

attribute [local irreducible] sec sectionValue graphPlane chartMetric areaSq

private abbrev Speeds := ℝ × ℝ
private abbrev ChartInput := Anchor × E × E

private def angular (z : Anchor) (u : E) : Speeds :=
  (dot (cross z.2 z.1.1) u.1, dot (cross z.2 z.1.2) u.2)

private def normal (z : Anchor) (u : E) : Speeds :=
  (dot z.2 u.1, dot z.2 u.2)

private def column (z : Anchor) (a n : Speeds) : E :=
  (a.1 • cross z.2 z.1.1 + n.1 • z.2, a.2 • cross z.2 z.1.2 + n.2 • z.2)

private theorem component_eq {x m u : Vec} (hx : dot x x = 1) (hm : dot m m = 1)
    (h : dot m x = 0) (ht : dot x u = 0) :
    dot (cross m x) u • cross m x + dot m u • m = u := by
  have e := orthogonal_expansion hx hm ((dot_comm x m).trans h) ht
  have hs : dot (cross x m) u • cross x m = dot (cross m x) u • cross m x := by
    ext <;> simp [cross, dot] <;> ring
  rwa [hs, add_comm] at e

private theorem column_eq {z : Anchor} (h : z ∈ anchors) {u : E} (ht : tangentAt z.1 u) :
    column z (angular z u) (normal z u) = u :=
  Prod.ext (component_eq h.1.1 h.2.1 h.2.2.1 ht.1) (component_eq h.1.2 h.2.1 h.2.2.2 ht.2)

private theorem normal_zero {z : Anchor} {u : E} (h : aligned z.2 u) : normal z u = 0 :=
  Prod.ext h.1 h.2

private theorem angular_eq {z : Anchor} (hz : z ∈ anchors) {u : E}
    (ht : tangentAt z.1 u) (ha : aligned z.2 u) :
    (angular z u).1 • torusU z.1 z.2 + (angular z u).2 • torusV z.1 z.2 = u := by
  have e := column_eq hz ht
  rw [normal_zero ha] at e
  simpa [column, torusU, torusV, show (zero3 : Vec) = 0 from rfl] using e

private def det (a b : Speeds) : ℝ := a.1 * b.2 - a.2 * b.1

private def jac (p : ChartInput) : ℝ := det (angular p.1 p.2.1) (angular p.1 p.2.2)

private theorem jac_ne {z : Anchor} (hz : z ∈ anchors) {u v : E}
    (hu : tangentAt z.1 u) (hv : tangentAt z.1 v) (hi : Independent u v)
    (a : aligned z.2 u) (b : aligned z.2 v) : jac (z,u,v) ≠ 0 := by
  let f : Frame ℝ := ⟨z.1, u, v, hz.1, hu, hv, hi⟩
  have h := areaSq_basis (chartMetric 0 0 z.1 0) (chartMetric_symm 0 0 z.1 0)
    (torusU z.1 z.2) (torusV z.1 z.2)
    (angular z u).1 (angular z u).2 (angular z v).1 (angular z v).2
  intro he
  change det (angular z u) (angular z v) = 0 at he
  unfold det at he
  rw [angular_eq hz hu a, angular_eq hz hv b, he, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  exact (frame_area_pos admissible_zero f).ne' h

private def differenceWeights (a b : Speeds) : Speeds :=
  (-(b.2 + b.1) / det a b, (a.1 + a.2) / det a b)

private def sumWeights (a b : Speeds) : Speeds :=
  ((b.2 - b.1) / det a b, (a.1 - a.2) / det a b)

private def combine (k a b : Speeds) : Speeds := k.1 • a + k.2 • b

private theorem angular_inverse (a b : Speeds) (h : det a b ≠ 0) :
    combine (differenceWeights a b) a b = (-1, 1) ∧ combine (sumWeights a b) a b = (1, 1) := by
  constructor <;> apply Prod.ext <;>
    simp only [combine, differenceWeights, sumWeights, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    generalize eq : det a b = j at * <;> field_simp [h] <;> rw [← eq] <;> unfold det <;> ring

private theorem weights_det_ne (a b : Speeds) (h : det a b ≠ 0) :
    det (differenceWeights a b) (sumWeights a b) ≠ 0 := by
  have e : det (differenceWeights a b) (sumWeights a b) = -2 / det a b := by
    change (-(b.2 + b.1) / det a b) * ((a.1 - a.2) / det a b) -
      ((a.1 + a.2) / det a b) * ((b.2 - b.1) / det a b) = _
    generalize eq : det a b = j at *
    field_simp [h]
    rw [← eq]
    unfold det
    ring
  rw [e]
  exact div_ne_zero (by norm_num) h

private theorem column_combine (z : Anchor) (k a n b r : Speeds) :
    k.1 • column z a n + k.2 • column z b r =
      column z (combine k a b) (combine k n r) := by
  ext <;> simp [column, combine] <;> ring

private def slopes (n r : Speeds) : Four :=
  ((n.1 - n.2) / 2, (r.1 + r.2) / 2, (n.1 + n.2) / 2, (r.1 - r.2) / 2)

private theorem graph_columns (z : Anchor) (n r : Speeds) :
    dColumn z (slopes n r).1 (slopes n r).2.2.1 = column z (-1,1) n ∧
    eColumn z (slopes n r).2.1 (slopes n r).2.2.2 = column z (1,1) r := by
  constructor <;> ext <;>
    simp only [dColumn, eColumn, torusVector, scale3, column, axial, slopes, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private def coordinates (p : ChartInput) : Four :=
  let a := angular p.1 p.2.1
  let b := angular p.1 p.2.2
  let n := normal p.1 p.2.1
  let r := normal p.1 p.2.2
  slopes (combine (differenceWeights a b) n r) (combine (sumWeights a b) n r)

private theorem section_coordinates (p : ChartInput) (hz : p.1 ∈ anchors)
    (hu : tangentAt p.1.1 p.2.1) (hv : tangentAt p.1.1 p.2.2) (hj : jac p ≠ 0) (t : ℝ) :
    sectionValue t 0 p.1.1 p.2.1 p.2.2 = sec t 0 (graphPlane p.1 hz (coordinates p)) := by
  let a := angular p.1 p.2.1
  let b := angular p.1 p.2.2
  let n := normal p.1 p.2.1
  let r := normal p.1 p.2.2
  let k := differenceWeights a b
  let l := sumWeights a b
  have au : column p.1 a n = p.2.1 := column_eq hz hu
  have av : column p.1 b r = p.2.2 := column_eq hz hv
  obtain ⟨dk, el⟩ := angular_inverse a b hj
  obtain ⟨dCol, eCol⟩ := graph_columns p.1 (combine k n r) (combine l n r)
  have dVec := column_combine p.1 k a n b r
  have eVec := column_combine p.1 l a n b r
  rw [au, av, dk, ← dCol] at dVec
  rw [au, av, el, ← eCol] at eVec
  have eqn := sectionValue_basis t 0 hz.1 p.2.1 p.2.2 k.1 k.2 l.1 l.2 (weights_det_ne a b hj)
  rw [dVec, eVec] at eqn
  simpa only [sec, graphPlane, graph, coordinates] using eqn.symm

private theorem continuous_jac : Continuous jac := by
  unfold jac det angular dot cross
  fun_prop

private theorem continuousAt_coordinates {p : ChartInput} (h : jac p ≠ 0) :
    ContinuousAt coordinates p := by
  unfold jac det angular dot cross at h
  unfold coordinates slopes combine differenceWeights sumWeights det angular normal dot cross
  fun_prop (disch := exact h)

private theorem coordinates_zero {z : Anchor} {u v : E} (a : aligned z.2 u) (b : aligned z.2 v) :
    coordinates (z,u,v) = 0 := by
  simp [coordinates, normal_zero a, normal_zero b, combine, slopes]

/-- Every nearby pair of tangent columns at a valid anchor has graph coordinates of norm below
the prescribed radius, with the same sectional value at every time. -/
theorem graph_coverage {z : Anchor} (hz : z ∈ anchors) {u v : E}
    (hu : tangentAt z.1 u) (hv : tangentAt z.1 v) (hi : Independent u v)
    (a : aligned z.2 u) (b : aligned z.2 v) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ p : Anchor × E × E in 𝓝 (z,u,v),
      ∀ h : p.1 ∈ anchors, tangentAt p.1.1 p.2.1 → tangentAt p.1.1 p.2.2 →
        ∃ w : Four, ‖w‖ < d ∧ ∀ t : ℝ, sectionValue t 0 p.1.1 p.2.1 p.2.2 =
          sec t 0 (graphPlane p.1 h w) := by
  have hj := jac_ne hz hu hv hi a b
  have h₀ : ‖coordinates (z,u,v)‖ < d := by simpa [coordinates_zero a b] using hd
  filter_upwards [continuous_jac.continuousAt.eventually_ne hj,
    (continuousAt_coordinates hj).norm.eventually_lt continuousAt_const h₀] with p hp hs
  intro hz' hu' hv'
  exact ⟨coordinates p, hs, section_coordinates p hz' hu' hv' hp⟩

end Hopf.Ambient.Deformation
