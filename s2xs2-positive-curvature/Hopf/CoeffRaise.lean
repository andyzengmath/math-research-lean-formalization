import Hopf.CoeffShapeRate

/-!
# Raising the two normal components of the first variation
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {a b k : Vec → ℝ} {z : Anchor}

private theorem tangent_unique {x y : E} (hx : tangentAt z.1 x) (hy : tangentAt z.1 y)
    (he : ∀ w, tangentAt z.1 w → half z.1 x w = half z.1 y w) : x = y := by
  by_contra hn
  have pos : 0 < half z.1 (x-y) (x-y) :=
    mul_pos (by norm_num : (0:ℝ) < 1/2) (metric_pos zero_le_one z.1 _ (sub_ne_zero.mpr hn))
  rw [map_sub (half z.1),sub_apply,map_sub,map_sub,he _ hx,he _ hy,sub_self] at pos
  exact (lt_irrefl _ pos)

attribute [local irreducible] along across half rayAccel

theorem ModeData.time_vector (h : ModeData g P Q a b k) (hz : z ∈ anchors) (v : Four)
    (i j : Param) :
    d eU (fun p ↦ rayAccel g z v p i j) 0 =
      across z (raisedShape (cAxis z) (sAxis z) (a z.2) (b z.2) i j) := by
  obtain ⟨ht,hang,hperp⟩ := h.time_pair hz v i j
  apply tangent_unique (z := z) ht (across_tangent hz _)
  intro w hw
  obtain ⟨l,n,rfl⟩ := tangent_components hz hw
  rw [map_add,map_add,hang,hperp,half_sym z.1 _ (along z l),half_orthogonal hz,
    half_across hz,normalPair_shape (cAxis_abs hz)]

theorem rayMetric_zero (h : Regular g) {u w : E}
    (hu : tangentAt z.1 u) (hw : tangentAt z.1 w) :
    rayMetric g z 0 u w = half z.1 u w := by
  change chartOf g 0 z.1 0 u w = _
  rw [chartOf_zero h.zero]
  change 1/2 * Parametric.centered 1 z.1 0 u w = _
  rw [centered_at 1 hu hw]
  unfold half
  rfl

end Hopf.Ambient.Reduction.Auxiliary
