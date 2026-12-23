import Hopf.SurfaceForms
import Hopf.SurfaceLatitude
import Hopf.SurfaceEntry

/-!
# Infinitesimal pullback of an ambient symmetric tensor

The mixed terms are expressed by a covector along the torus and
the variation of the lowered acceleration. This is the form in
which symmetrized derivatives disappear under the angular curl.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

def generator : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun := L
  map_add' := by
    intro u v
    ext <;> simp [L, orbit, cross, eB, add_comm]
  map_smul' := by
    intro c v
    ext <;> simp [L, orbit, cross, eB]
}

@[simp]
theorem generator_apply (v : E) : generator v = L v := rfl

@[fun_prop]
theorem smooth_L {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X} {P : X → E}
    (h : ContDiffAt ℝ ∞ P z) : ContDiffAt ℝ ∞ (fun y ↦ L (P y)) z :=
  generator.contDiff.contDiffAt.comp z h

theorem d_L {P : Param → E} {x : Param} (hp : DifferentiableAt ℝ P x) (a : Param) :
    d a (fun y ↦ L (P y)) x = L (d a P x) :=
  DFunLike.congr_fun (generator.hasFDerivAt.comp x hp.hasFDerivAt).fderiv a

def orbitBelt (x : Param) : E := L (belt x)

def pullRate (A : E → Form) (N : Param → E) (i j x : Param) : ℝ :=
  fderiv ℝ A (belt x) (N x) (d i belt x) (d j belt x) +
    A (belt x) (d i N x) (d j belt x) + A (belt x) (d i belt x) (d j N x)

def loweredShape (A : E → Form) (n : E) (i j x : Param) : ℝ :=
  A (belt x) (d i (d j belt) x) n +
    lower (fderiv ℝ A (belt x)) (d i belt x) (d j belt x) n

def crossEntry (A : E → Form) (N : Param → E) (j x : Param) : ℝ :=
  A (belt x) (N x) (d j belt x)

def innerL (t : ℝ) (N : Param → E) (x : Param) : ℝ :=
  baseForm t (belt x) (N x) (orbitBelt x)

def crossRate (t : ℝ) (N : Param → E) (j x : Param) : ℝ :=
  fderiv ℝ (baseForm t) (belt x) (N x) (orbitBelt x) (d j belt x) +
    baseForm t (belt x) (L (N x)) (d j belt x) +
    baseForm t (belt x) (orbitBelt x) (d j N x)

attribute [local irreducible] baseForm lieForm gForm initial

theorem smooth_belt_at (x : Param) : ContDiffAt ℝ ∞ belt x := smooth_belt contDiffAt_id

theorem smooth_orbitBelt (x : Param) : ContDiffAt ℝ ∞ orbitBelt x :=
  smooth_L (smooth_belt_at x)

theorem d_orbit (j x : Param) : d j orbitBelt x = L (d j belt x) :=
  d_L ((smooth_belt_at x).differentiableAt (by simp)) j

theorem smooth_base_at (t : ℝ) {p : E} (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ (baseForm t) p := smooth_baseForm contDiffAt_const contDiffAt_id hp

theorem smooth_lie_at (t : ℝ) (p : E) :
    ContDiffAt ℝ ∞ (lieForm t) p := smooth_lieForm contDiffAt_const contDiffAt_id

theorem base_deriv (t : ℝ) {p : E} (hp : unitSphereProduct p) (w u v : E) :
    fderiv ℝ (baseForm t) p w u v = dInitial t p w u v := by
  rw [← form_derivative ((smooth_base_at t hp).differentiableAt (by simp))]
  simp only [base_apply, dInitial]

theorem lie_slots (t : ℝ) {p : E} (hp : unitSphereProduct p) (u v : E) :
    lieForm t p u v = fderiv ℝ (baseForm t) p (L p) u v +
      baseForm t p (L u) v + baseForm t p u (L v) := by
  rw [lie_apply, base_apply, base_apply, base_deriv t hp]
  exact lieInitial_eq t p u v hp

theorem lowerL_form (t : ℝ) {p : E} (hp : unitSphereProduct p) (u n : E) :
    lowerL t p u n =
      baseForm t p (L u) n + lower (fderiv ℝ (baseForm t) p) u (L p) n := by
  rw [lowerL, lower_apply, base_apply, base_deriv t hp, base_deriv t hp, base_deriv t hp]

variable {N : Param → E} {x : Param} {A : E → Form}

theorem d_crossEntry (ha : DifferentiableAt ℝ A (belt x))
    (hn : DifferentiableAt ℝ N x) (i j : Param) :
    d i (crossEntry A N j) x =
      fderiv ℝ A (belt x) (d i belt x) (N x) (d j belt x) +
        A (belt x) (d i N x) (d j belt x) +
        A (belt x) (N x) (d i (d j belt) x) := by
  have hb := (smooth_belt_at x).differentiableAt (by simp)
  have hd := (smooth_d (smooth_belt_at x) j).differentiableAt (by simp)
  exact (d_pair (ha.comp x hb) hn hd i).trans (by rw [d_chain ha hb]; rfl)

/-- First variation of the tangential restriction of a symmetric form. -/
theorem pullRate_eq (ha : DifferentiableAt ℝ A (belt x)) (hs : ∀ p, Symmetric (A p))
    (hn : DifferentiableAt ℝ N x) (i j : Param) :
    pullRate A N i j x =
      d i (crossEntry A N j) x + d j (crossEntry A N i) x -
        2 * loweredShape A (N x) i j x := by
  have h := derivative_symm ha hs
  rw [pullRate, d_crossEntry ha hn, d_crossEntry ha hn, loweredShape, lower_apply,
    d_comm (smooth_belt_at x) j i, h _ (N x), h _ (N x),
    hs _ (N x) (d i (d j belt) x), hs _ (d j N x)]
  ring

theorem d_innerL (t : ℝ) (hn : DifferentiableAt ℝ N x) (j : Param) :
    d j (innerL t N) x =
      fderiv ℝ (baseForm t) (belt x) (d j belt x) (N x) (orbitBelt x) +
        baseForm t (belt x) (d j N x) (orbitBelt x) +
        baseForm t (belt x) (N x) (L (d j belt x)) := by
  have ha := (smooth_base_at t (belt_unit x)).differentiableAt (by simp)
  have hb := (smooth_belt_at x).differentiableAt (by simp)
  have hd := (smooth_orbitBelt x).differentiableAt (by simp)
  exact (d_pair (ha.comp x hb) hn hd j).trans (by rw [d_chain ha hb, d_orbit]; rfl)

theorem crossRate_eq (t : ℝ) (hn : DifferentiableAt ℝ N x) (j : Param) :
    crossRate t N j x =
      d j (innerL t N) x + crossEntry (lieForm t) N j x -
        2 * lowerL t (belt x) (d j belt x) (N x) := by
  have h := derivative_symm ((smooth_base_at t (belt_unit x)).differentiableAt (by simp))
    (base_symm t)
  rw [crossRate, d_innerL t hn, crossEntry, lie_slots t (belt_unit x),
    lowerL_form t (belt_unit x), lower_apply, orbitBelt, h _ (N x), h _ (N x),
    h _ (d j belt x) (L _), base_symm t _ (N x), base_symm t _ (d j N x)]
  ring

theorem crossRate_orbit (t : ℝ) (j x : Param) :
    crossRate t orbitBelt j x = crossEntry (lieForm t) orbitBelt j x := by
  rw [crossRate, crossEntry, lie_slots t (belt_unit x), d_orbit, orbitBelt]

theorem innerL_orbit (t : ℝ) (j x : Param) :
    d j (innerL t orbitBelt) x = 2 * lowerL t (belt x) (d j belt x) (orbitBelt x) := by
  have h := crossRate_eq t ((smooth_orbitBelt x).differentiableAt (by simp)) j
  rw [crossRate_orbit] at h
  linarith only [h]

theorem smooth_innerL (t : ℝ) (hn : ContDiffAt ℝ ∞ N x) :
    ContDiffAt ℝ ∞ (innerL t N) x :=
  (((smooth_base_at t (belt_unit x)).comp x (smooth_belt_at x)).clm_apply hn).clm_apply
    (smooth_orbitBelt x)

theorem smooth_crossEntry (ha : ContDiffAt ℝ ∞ A (belt x)) (hn : ContDiffAt ℝ ∞ N x)
    (i : Param) : ContDiffAt ℝ ∞ (crossEntry A N i) x :=
  ((ha.comp x (smooth_belt_at x)).clm_apply hn).clm_apply (smooth_d (smooth_belt_at x) i)

theorem smooth_loweredShape (ha : ContDiffAt ℝ ∞ A (belt x)) (hn : ContDiffAt ℝ ∞ N x)
    (i j : Param) :
    ContDiffAt ℝ ∞ (fun y ↦ loweredShape A (N y) i j y) x := by
  have hb := smooth_belt_at x
  have hd := (ha.fderiv_right (m := ∞) (by simp)).comp x hb
  have hg := ha.comp x hb
  have hi := smooth_d hb i
  have hj := smooth_d hb j
  have hij := smooth_d hj i
  simp only [loweredShape, lower_apply, Function.comp_def] at *
  fun_prop

end Hopf.Ambient.Surface
