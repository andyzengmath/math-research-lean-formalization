import Hopf.FlagVelocity
import Hopf.FlatIdentification

/-!
# Angular momenta as coordinates for lifted frames

Quarter-turn each sphere component using its own unit point. This preserves
the oriented area and identifies a flat frame with two independent columns of
multiples of a single axis, even if the points are collinear.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

def flags (p u : E) : E := moment p (lift p u).1

def projectFlags (p A : E) : E := down p (moment A p)

theorem moment_tangent (p u : E) : tangentAt p (moment p u) := by
  constructor <;> simp [moment, dot, cross] <;> ring

theorem flags_tangent (p u : E) : tangentAt p (flags p u) := moment_tangent _ _

theorem projectFlags_tangent (p A : E) : tangentAt p (projectFlags p A) := by
  let w := moment A p
  let a := (1/2 : ℝ) • orbitAdj p w
  have hw : tangentAt p w := by
    constructor <;> simp [w, moment, dot, cross] <;> ring
  have ha := orbit_tangent p a
  change tangentAt p (add6 w (orbit p a))
  simp only [tangentAt, add6, dot_add_right, hw.1, hw.2, ha.1, ha.2, add_zero, and_self]

theorem lift_down {p : E} (hp : unitSphereProduct p) (P : E) : (lift p (down p P)).1 = P := by
  have eq (u : E) : cometricOp p u = (2/3 : ℝ) • down p u := by
    ext <;> simp [cometricOp, add6, add3, scale6, scale3, down, orbit, cross] <;> ring
  have e := congrArg (fun u ↦ starOp p ((2/3 : ℝ) • u)) (down_lift hp (down p P))
  simp only [← eq, starOp_cometricOp p hp] at e
  exact e

private theorem turn_back {x u : Vec} (hx : dot x x = 1) (hu : dot x u = 0) :
    cross (cross x u) x = u := by
  have e : cross (cross x u) x = dot x x • u - dot x u • x := by
    ext <;> simp [dot, cross] <;> ring
  rw [e, hx, hu, one_smul, zero_smul, sub_zero]

private theorem turn_forward {x u : Vec} (hx : dot x x = 1) (hu : dot x u = 0) :
    cross x (cross u x) = u := by
  have e : cross x (cross u x) = cross (cross x u) x := by
    ext <;> simp [cross] <;> ring
  rw [e, turn_back hx hu]

theorem project_flags {p u : E} (hp : unitSphereProduct p) (hu : tangentAt p u) :
    projectFlags p (flags p u) = u := by
  have h := lift_tangent hu
  have e : moment (flags p u) p = (lift p u).1 :=
    Prod.ext (turn_back hp.1 h.1) (turn_back hp.2 h.2)
  rw [projectFlags, e, down_lift hp]

theorem flags_project {p A : E} (hp : unitSphereProduct p) (hA : tangentAt p A) :
    flags p (projectFlags p A) = A := by
  rw [flags, projectFlags, lift_down hp]
  exact Prod.ext (turn_forward hp.1 hA.1) (turn_forward hp.2 hA.2)

private theorem turn_area {x u v : Vec} (hx : dot x x = 1) (hu : dot x u = 0)
    (hv : dot x v = 0) : cross (cross x u) (cross x v) = cross u v := by
  have e : cross (cross x u) (cross x v) =
      dot x x • cross u v - dot x u • cross x v - dot x v • cross u x := by
    ext <;> simp [dot, cross] <;> ring
  rw [e, hx, hu, hv, one_smul, zero_smul, zero_smul, sub_zero, sub_zero]

def flagAreas (A B : E) : Total :=
  ((cross A.1 B.1, cross A.2 B.2), (1/4 : ℝ) • cross (A.1 + A.2) (B.1 + B.2))

def areaTriple (x : Frame ℝ) : Total := ((areaX x, areaY x), areaRot x)

theorem areas_eq_flags (x : Frame ℝ) :
    areaTriple x = flagAreas (flags x.p x.u) (flags x.p x.v) := by
  have h := lift_tangent x.hu
  have k := lift_tangent x.hv
  refine Prod.ext (Prod.ext (turn_area x.hp.1 h.1 k.1).symm (turn_area x.hp.2 h.2 k.2).symm) ?_
  change cross (lift x.p x.u).2 (lift x.p x.v).2 =
    (1/4 : ℝ) • cross (orbitAdj x.p (lift x.p x.u).1) (orbitAdj x.p (lift x.p x.v).1)
  rw [lift_moment x.hp, lift_moment x.hp]
  ext <;> simp [cross] <;> ring

theorem axial_project {p : E} {m : Vec} (hm : dot m m = 1) (ha : aligned m p)
    (a c : ℝ) : aligned m (projectFlags p (axial m a c)) := by
  apply aligned_down hm ha
  constructor <;> simp [moment, axial, dot, cross] <;> ring

private theorem flag_independent (x : Frame ℝ) :
    Independent (flags x.p x.u) (flags x.p x.v) := by
  let P := flags x.p x.u
  let Q := flags x.p x.v
  intro a b hab
  change a • P + b • Q = 0 at hab
  have e (A B : E) : moment (a • A + b • B) x.p =
      a • moment A x.p + b • moment B x.p := by
    ext <;> simp [moment, cross] <;> ring
  apply independent_lifts x a b
  have hu : moment P x.p = (lift x.p x.u).1 :=
    Prod.ext (turn_back x.hp.1 (lift_tangent x.hu).1) (turn_back x.hp.2 (lift_tangent x.hu).2)
  have hv : moment Q x.p = (lift x.p x.v).1 :=
    Prod.ext (turn_back x.hp.1 (lift_tangent x.hv).1) (turn_back x.hp.2 (lift_tangent x.hv).2)
  have H := e P Q
  rw [hab, hu, hv] at H
  exact H.symm.trans (by ext <;> simp [moment, cross, zero6, zero3])

private theorem axial_det {a b c d : ℝ} {m : Vec}
    (hi : Independent (axial m a c) (axial m b d)) : a*d - b*c ≠ 0 := by
  intro he
  have lin (r s : ℝ) (h₁ : r*a + s*b = 0) (h₂ : r*c + s*d = 0) : r = 0 ∧ s = 0 := by
    apply hi
    change r • axial m a c + s • axial m b d = 0
    apply Prod.ext <;>
      simp only [axial, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_smul,
        ← add_smul, h₁, h₂, zero_smul, Prod.fst_zero, Prod.snd_zero]
  have h := lin d (-c) (by linarith) (by ring)
  have k := lin b (-a) (by ring) (by linarith)
  exact one_ne_zero (lin 1 0 (by linarith) (by linarith)).1

theorem flag_basis {x : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m x.p)
    (hu : aligned m x.u) (hv : aligned m x.v) :
    ∃ a b c d : ℝ, flags x.p x.u = axial m a c ∧ flags x.p x.v = axial m b d ∧
      a*d - b*c ≠ 0 := by
  obtain ⟨a, c, e, f⟩ := lift_flag_pair hm hp hu
  obtain ⟨b, d, g, h⟩ := lift_flag_pair hm hp hv
  have u : flags x.p x.u = axial m a c := Prod.ext e f
  have v : flags x.p x.v = axial m b d := Prod.ext g h
  exact ⟨a, b, c, d, u, v, axial_det (by rw [← u, ← v]; exact flag_independent x)⟩

end Hopf.Ambient.Cheeger
