import Hopf.NormalChart
import Hopf.SphereChart

/-!
# Four-dimensional stereographic charts for the product of spheres

A basis at a fixed center identifies the kernel of the two radial pairings with
`Normal.Space`. No compatibility of the basis choices at different centers is needed.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

/-- Linear coordinates for the tangent space at a fixed point. -/
structure TangentBasis (p : E) where
  embed : Normal.Space →L[ℝ] E
  recover : E →L[ℝ] Normal.Space
  tangent : ∀ u, tangentAt p (embed u)
  left : ∀ u, recover (embed u) = u
  right : ∀ {w}, tangentAt p w → embed (recover w) = w

private def radialPair (p : E) : E →ₗ[ℝ] ℝ × ℝ where
  toFun w := (dot p.1 w.1, dot p.2 w.2)
  map_add' u v := Prod.ext (dot_add_right p.1 u.1 v.1) (dot_add_right p.2 u.2 v.2)
  map_smul' s v := Prod.ext (dot_scale_right s p.1 v.1) (dot_scale_right s p.2 v.2)

private theorem mem_ker_radial {p w : E} : w ∈ (radialPair p).ker ↔ tangentAt p w := by
  change (dot p.1 w.1, dot p.2 w.2) = (0, 0) ↔ _
  exact Prod.ext_iff

/-- At each unit pair, the two independent radial equations leave four tangent coordinates. -/
theorem tangent_basis {p : E} (hp : unitSphereProduct p) : Nonempty (TangentBasis p) := by
  have hs : Function.Surjective (radialPair p) := by
    rintro ⟨a, b⟩
    refine ⟨(a • p.1, b • p.2), Prod.ext ?_ ?_⟩
    · change dot p.1 (scale3 a p.1) = a
      rw [dot_scale_right, hp.1, mul_one]
    · change dot p.2 (scale3 b p.2) = b
      rw [dot_scale_right, hp.2, mul_one]
  have hd := (radialPair p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  norm_num [E, V6, V3, Module.finrank_prod] at hd
  let K := (radialPair p).ker
  let e : Normal.Space ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by
    norm_num [Normal.Space, Surface.Param, Module.finrank_prod]
    dsimp [K]
    omega)
  let f := K.subtype.comp e.toLinearMap
  have hf : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective)
  refine ⟨⟨f.toContinuousLinearMap, f.leftInverse.toContinuousLinearMap, ?_, ?_, ?_⟩⟩
  · intro u
    exact mem_ker_radial.mp (e u).property
  · exact LinearMap.leftInverse_apply_of_inj hf
  · intro w hw
    let v : K := ⟨w, mem_ker_radial.mpr hw⟩
    have hv : f (e.symm v) = w := congrArg Subtype.val (e.apply_symm_apply v)
    change f (f.leftInverse w) = w
    rw [← hv, LinearMap.leftInverse_apply_of_inj hf]

def localPoint {p : E} (B : TangentBasis p) (z : Normal.Space) : E :=
  chart p (B.embed z)

def localCoordinates {p : E} (B : TangentBasis p) (q : E) : Normal.Space :=
  B.recover (chartInv p q)

variable {p q : E} (B : TangentBasis p)

theorem smooth_localPoint : ContDiff ℝ ∞ (localPoint B) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    smooth_chart (p := fun _ ↦ p) contDiffAt_const B.embed.contDiff.contDiffAt

theorem smooth_localCoordinates {y : E} (hy : chartPatch p y) :
    ContDiffAt ℝ ∞ (localCoordinates B) y :=
  B.recover.contDiff.contDiffAt.comp y
    (smooth_chartInv (p := fun _ ↦ p) contDiffAt_const (y := id) contDiffAt_id hy)

theorem localPoint_unit (hp : unitSphereProduct p) (z : Normal.Space) :
    unitSphereProduct (localPoint B z) :=
  chart_unit p _ hp (B.tangent z)

theorem localPoint_mem_patch (hp : unitSphereProduct p) (z : Normal.Space) :
    chartPatch p (localPoint B z) :=
  chart_mem_patch p _ hp (B.tangent z)

@[simp] theorem localPoint_zero : localPoint B 0 = p := by simp [localPoint]

theorem localCoordinates_localPoint (hp : unitSphereProduct p) (z : Normal.Space) :
    localCoordinates B (localPoint B z) = z := by
  rw [localCoordinates, localPoint, chartInv_chart _ _ hp (B.tangent z), B.left]

@[simp] theorem localCoordinates_center (hp : unitSphereProduct p) :
    localCoordinates B p = 0 := by
  simpa using localCoordinates_localPoint B hp 0

theorem localPoint_localCoordinates (hp : unitSphereProduct p) (hy : unitSphereProduct q)
    (hq : chartPatch p q) : localPoint B (localCoordinates B q) = q := by
  rw [localPoint, localCoordinates, B.right (chartInv_tangent _ _ hp), chart_chartInv _ _ hp hy hq]

theorem localPoint_fderiv_zero : fderiv ℝ (localPoint B) 0 = B.embed := by
  have hc : ContDiffAt ℝ ∞ (chart p) (B.embed 0) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := id) contDiffAt_id
  rw [show localPoint B = chart p ∘ B.embed from rfl, fderiv_comp _
    (hc.differentiableAt (by simp)) B.embed.differentiableAt, B.embed.fderiv, map_zero]
  exact ContinuousLinearMap.ext fun u ↦ chart_fderiv_zero p (B.embed u)

/-- Smoothness on the overlap only requires the target patch at the image point. -/
theorem smooth_transition (C : TangentBasis q) {z : Normal.Space}
    (hz : chartPatch q (localPoint B z)) :
    ContDiffAt ℝ ∞ (localCoordinates C ∘ localPoint B) z :=
  (smooth_localCoordinates C hz).comp z (smooth_localPoint B).contDiffAt

theorem isOpen_transition_domain (q : E) :
    IsOpen {z | chartPatch q (localPoint B z)} :=
  (isOpen_chartPatch q).preimage (smooth_localPoint B).continuous

end Hopf.Ambient.Cheeger.Parametric
