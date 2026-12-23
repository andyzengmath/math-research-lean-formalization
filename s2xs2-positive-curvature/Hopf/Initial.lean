import Hopf.MetricAlgebra
import Hopf.Analysis

/-!
# Smoothness of the ambient extension of the first deformation

The estimates at a unit pair are ambient estimates. In particular the first
derivative used in the lowered connection can be taken in a fixed vector space.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

abbrev E := V6 ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {a b : X → V3 ℝ} {p u v : X → E} {t : X → ℝ}

@[fun_prop]
theorem smooth_dot (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z ↦ dot (a z) (b z)) x := by
  unfold dot
  fun_prop

@[fun_prop]
theorem smooth_cross (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z ↦ cross (a z) (b z)) x := by
  unfold cross
  fun_prop

@[fun_prop]
theorem smooth_scale3 (ht : ContDiffAt ℝ ∞ t x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun z ↦ scale3 (t z) (a z)) x := by
  unfold scale3
  fun_prop

@[fun_prop]
theorem smooth_add3 (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z ↦ add3 (a z) (b z)) x := by
  unfold add3
  fun_prop

@[fun_prop]
theorem smooth_sub3 (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z ↦ sub3 (a z) (b z)) x := by
  unfold sub3
  fun_prop

@[fun_prop]
theorem smooth_orbit (hp : ContDiffAt ℝ ∞ p x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun z ↦ orbit (p z) (a z)) x := by
  unfold orbit
  fun_prop

@[fun_prop]
theorem smooth_solve3 (hp : ContDiffAt ℝ ∞ p x) (ha : ContDiffAt ℝ ∞ a x)
    (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ solve3 (p z) (a z)) x := by
  have den : ContDiffAt ℝ ∞ (fun z ↦ denominator (p z)) x := by
    unfold denominator
    fun_prop
  simp only [solve3]
  fun_prop (disch := assumption)

@[fun_prop]
theorem smooth_star (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ star (p z) (u z) (v z)) x := by
  unfold star starOp dot6 scale6 sub6 orbitAdj
  fun_prop (disch := assumption)

@[fun_prop]
private theorem smooth_iota (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun z ↦ iota (p z)) x := by
  unfold iota
  fun_prop

@[fun_prop]
private theorem smooth_hLabel (e : V3 ℝ) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z ↦ hLabel e (p z) (u z) (v z)) x := by
  unfold hLabel symProd nuX nuY rhoX rhoY
  fun_prop

@[fun_prop]
private theorem smooth_kLabel (e : V3 ℝ) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z ↦ kLabel e (p z) (u z) (v z)) x := by
  unfold kLabel symProd psi rhoX rhoY
  fun_prop

@[fun_prop]
theorem smooth_initial (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ initial (t z) (p z) (u z) (v z)) x := by
  unfold initial rhoY
  fun_prop (disch := assumption)

end Hopf.Ambient
