import Hopf.FlagSpace
import Hopf.FlagCurves
import Hopf.FrameVelocity

/-!
# Six equations for sphere points and tangent columns

These equations are polynomial in the original ambient coordinates. The factor
one half in the two unit equations simplifies their differential.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Cheeger

def sphereEquations (z : Columns) : E :=
  let p := z.1
  let u := z.2.1
  let v := z.2.2
  (((dot p.1 p.1 - 1) / 2, dot p.1 u.1, dot p.1 v.1),
    ((dot p.2 p.2 - 1) / 2, dot p.2 u.2, dot p.2 v.2))

theorem sphereEquations_zero (z : Columns) :
    sphereEquations z = 0 ↔ unitSphereProduct z.1 ∧
      tangentAt z.1 z.2.1 ∧ tangentAt z.1 z.2.2 := by
  simp [sphereEquations, Prod.ext_iff, tangentAt, unitSphereProduct, sub_eq_zero]
  tauto

theorem sphereEquations_smooth (z : Columns) : ContDiffAt ℝ ∞ sphereEquations z := by
  have p : ContDiffAt ℝ ∞ Prod.fst z := contDiffAt_fst
  have f : ContDiffAt ℝ ∞ Prod.snd z := contDiffAt_snd
  have aux {x u v : Columns → Vec}
      (hx : ContDiffAt ℝ ∞ x z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
      ContDiffAt ℝ ∞ (fun w ↦ ((dot (x w) (x w) - 1) / 2,
        dot (x w) (u w), dot (x w) (v w))) z :=
    (((smooth_dot hx hx).sub contDiffAt_const).div_const 2).prodMk
      ((smooth_dot hx hu).prodMk (smooth_dot hx hv))
  exact (aux p.fst f.fst.fst f.snd.fst).prodMk (aux p.snd f.fst.snd f.snd.snd)

private theorem deriv_unit {f : ℝ → Vec} {v : Vec} (h : HasDerivAt f v 0) :
    HasDerivAt (fun s ↦ (dot (f s) (f s) - 1) / 2) (dot (f 0) v) 0 := by
  apply (((derivDot h h).sub_const 1).div_const 2).congr_deriv
  rw [dot_comm v]
  ring

theorem sphereEquations_deriv {y : ℝ → Columns} {w : Columns} (h : HasDerivAt y w 0) :
    HasDerivAt (fun s ↦ sphereEquations (y s))
      (constraintMap (y 0).1 (y 0).2.1 (y 0).2.2 w) 0 := by
  have p := derivFst h
  have u := derivFst (derivSnd h)
  have v := derivSnd (derivSnd h)
  have x := derivFst p
  have z := derivSnd p
  exact ((deriv_unit x).prodMk
    ((derivDot x (derivFst u)).prodMk (derivDot x (derivFst v)))).prodMk
      ((deriv_unit z).prodMk ((derivDot z (derivSnd u)).prodMk (derivDot z (derivSnd v))))

theorem sphereEquations_fderiv (z w : Columns) :
    fderiv ℝ sphereEquations z w = constraintMap z.1 z.2.1 z.2.2 w := by
  let y := fun s : ℝ ↦ z + s • w
  have h : HasDerivAt y w 0 := by
    simpa [y] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have hz : y 0 = z := by simp [y]
  have k := ((sphereEquations_smooth z).differentiableAt (by simp)).hasFDerivAt
  have hd := sphereEquations_deriv h
  rw [hz] at hd
  exact (k.comp_hasDerivAt_of_eq 0 h hz.symm).unique hd

theorem sphereEquations_surjective (z : Frame ℝ) :
    Function.Surjective (fderiv ℝ sphereEquations (columns z)) := by
  intro w
  obtain ⟨u, h⟩ := constraint_surjective z.hp z.hu z.hv w
  exact ⟨u, (sphereEquations_fderiv _ _).trans h⟩

end Hopf.Ambient.Cheeger
