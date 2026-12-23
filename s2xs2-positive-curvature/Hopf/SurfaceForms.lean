import Hopf.SurfaceSpin
import Hopf.SurfaceLower
import Hopf.Variation

/-!
# Bilinear forms for the metric variations

The linear coefficient uses the two opposite, unit shear parameters.
Its derivative in the point therefore needs no differentiation of an
inverse metric. The rotation derivative is bilinear by rotation of the
three arguments of the initial metric.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] gForm g initial

def baseForm (t : ℝ) := gForm t 0

def perturb (t : ℝ) (p : E) : Form :=
  (2 : ℝ)⁻¹ • (gForm t 1 p - gForm t (-1) p)

theorem base_apply (t : ℝ) (p u v : E) : baseForm t p u v = initial t p u v := by
  rw [baseForm, gForm_apply, g_initial]

theorem perturb_apply (t : ℝ) (p u v : E) : perturb t p u v = pTensor t p u v := by
  simp only [perturb, smul_apply, sub_apply, smul_eq_mul, gForm_apply, g, deformed, pTensor]
  ring

theorem base_symm (t : ℝ) (p : E) : Symmetric (baseForm t p) := by
  intro u v
  rw [base_apply, base_apply, initial_symm]

theorem perturb_zero (t : ℝ) {p : E} (hs : zs p = 0) (ht : zt p = 0) :
    perturb t p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [perturb_apply, pTensor]
  exact pTerm_eq_zero_of_heights t p _ hs ht u v

theorem lie_symm (t : ℝ) (p u v : E) :
    lieInitial t p u v = lieInitial t p v u := by
  apply (spin_initial t p u v).unique
  simpa only [initial_symm _ _ (spin _ v) (spin _ u)] using spin_initial t p v u

private theorem lie_add (t : ℝ) (p u v w : E) :
    lieInitial t p u (v + w) = lieInitial t p u v + lieInitial t p u w := by
  apply (spin_initial t p u (v+w)).unique
  have eq (s : ℝ) : initial t (spin s p) (spin s u) (spin s (v + w)) =
      initial t (spin s p) (spin s u) (spin s v) +
      initial t (spin s p) (spin s u) (spin s w) := by
    rw [spin_add, ← base_apply, map_add, base_apply, base_apply]
  simpa only [eq] using (spin_initial t p u v).fun_add (spin_initial t p u w)

private theorem lie_smul (t : ℝ) (p u v : E) (s : ℝ) :
    lieInitial t p u (s • v) = s * lieInitial t p u v := by
  apply (spin_initial t p u (s • v)).unique
  have eq (a : ℝ) : initial t (spin a p) (spin a u) (spin a (s • v)) =
      s * initial t (spin a p) (spin a u) (spin a v) := by
    rw [spin_smul, ← base_apply, map_smul, smul_eq_mul, base_apply]
  simpa only [eq] using (spin_initial t p u v).const_mul s

def lieForm (t : ℝ) (p : E) : Form :=
  bundle (lieInitial t p) (lie_symm t p) (lie_add t p) (lie_smul t p)

theorem lie_apply (t : ℝ) (p u v : E) : lieForm t p u v = lieInitial t p u v := rfl

theorem lie_symmetric (t : ℝ) (p : E) : Symmetric (lieForm t p) := lie_symm t p

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X} {t : X → ℝ}
  {p u v : X → E}

@[fun_prop]
theorem smooth_baseForm (ht : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z)
    (hx : unitSphereProduct (p z)) :
    ContDiffAt ℝ ∞ (fun y ↦ baseForm (t y) (p y)) z :=
  smooth_gForm ht contDiffAt_const hp hx

@[fun_prop]
theorem smooth_perturb (ht : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z)
    (hx : unitSphereProduct (p z)) :
    ContDiffAt ℝ ∞ (fun y ↦ perturb (t y) (p y)) z := by
  unfold perturb
  fun_prop (disch := assumption)

@[fun_prop]
theorem smooth_lieInitial (ht : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ lieInitial (t y) (p y) (u y) (v y)) z := by
  unfold lieInitial hLabel kLabelCross psi symProd nuX nuY rhoX rhoY
  fun_prop

@[fun_prop]
theorem smooth_lieForm (ht : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z) :
    ContDiffAt ℝ ∞ (fun y ↦ lieForm (t y) (p y)) z := by
  apply smooth_operator
  apply smooth_operator
  exact smooth_lieInitial ht.fst'.fst' hp.fst'.fst' contDiffAt_snd.fst' contDiffAt_snd

end Hopf.Ambient.Surface
