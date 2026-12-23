import Hopf.LabelDerivative
import Hopf.FlagDifferential
import Hopf.TimeFactor

/-!
# Differentiating the first tensor with moving inputs

When the acceleration of each input is radial, the derivatives of the
input vectors drop out of all four one-forms in the first perturbation.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

def radialRate (p : E) (U : ℝ → E) : Prop :=
  ∃ a b : ℝ, HasDerivAt U (a • p.1, b • p.2) 0

private theorem iota_deriv {f : ℝ → E} {u : E} (h : HasDerivAt f u 0) :
    HasDerivAt (fun s ↦ iota (f s)) (iota u) 0 :=
  (derivFst h).prodMk ((derivSnd h).const_smul (-1 : ℝ))

private theorem iota_rate {p : E} {f : ℝ → E} (h : radialRate p f) :
    radialRate (iota p) (fun s ↦ iota (f s)) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a, b, (iota_deriv h).congr_deriv ?_⟩
  ext <;> simp [iota, scale3]

private theorem fixed_cross {P : ℝ → Vec} {v : Vec} (e : Vec) (h : HasDerivAt P v 0) :
    HasDerivAt (fun s ↦ cross e (P s)) (cross e v) 0 := by
  apply (derivCross (hasDerivAt_const (0 : ℝ) e) h).congr_deriv
  ext <;> simp [crossRate, cross]

private theorem forms_deriv (e : Vec) {P U : ℝ → E} {d : E}
    (h : HasDerivAt P d 0) (hu : radialRate (P 0) U) :
    HasDerivAt (fun s ↦ nuX (P s) (U s)) (dNuX (P 0) d (U 0)) 0 ∧
    HasDerivAt (fun s ↦ nuY (P s) (U s)) (dNuY (P 0) d (U 0)) 0 ∧
    HasDerivAt (fun s ↦ rhoX e (P s) (U s)) (rhoX e d (U 0)) 0 ∧
    HasDerivAt (fun s ↦ rhoY e (P s) (U s)) (rhoY e d (U 0)) 0 := by
  have first (x y : Vec) (a : ℝ) : dot (cross x y) (a • x) = 0 := by
    simp [dot, cross]
    ring
  have second (x y : Vec) (a : ℝ) : dot (cross x y) (a • y) = 0 := by
    simp [dot, cross]
    ring
  obtain ⟨a, b, hu⟩ := hu
  have K := derivCross (derivFst h) (derivSnd h)
  refine ⟨(derivDot K (derivFst hu)).congr_deriv ?_,
    (derivDot K (derivSnd hu)).congr_deriv ?_,
    (derivDot (fixed_cross e (derivFst h)) (derivFst hu)).congr_deriv ?_,
    (derivDot (fixed_cross e (derivSnd h)) (derivSnd hu)).congr_deriv ?_⟩
  all_goals simp only [first, second, add_zero]; rfl

private theorem sym_deriv {a b : ℝ → E → ℝ} {U V : ℝ → E} (da db : E → ℝ)
    (hau : HasDerivAt (fun s ↦ a s (U s)) (da (U 0)) 0)
    (hav : HasDerivAt (fun s ↦ a s (V s)) (da (V 0)) 0)
    (hbu : HasDerivAt (fun s ↦ b s (U s)) (db (U 0)) 0)
    (hbv : HasDerivAt (fun s ↦ b s (V s)) (db (V 0)) 0) :
    HasDerivAt (fun s ↦ symProd (a s) (b s) (U s) (V s))
      (dSym (a 0) (b 0) da db (U 0) (V 0)) 0 := by
  apply ((hau.mul hbv).add (hbu.mul hav)).congr_deriv
  simp only [dSym, symProd]
  ring

theorem label_deriv (e : Vec) {P U V : ℝ → E} {d : E}
    (h : HasDerivAt P d 0) (hu : radialRate (P 0) U) (hv : radialRate (P 0) V) :
    HasDerivAt (fun s ↦ hLabel e (P s) (U s) (V s))
      (dLabel e (P 0) d (U 0) (V 0)) 0 := by
  obtain ⟨x, y, a, b⟩ := forms_deriv e h hu
  obtain ⟨X, Y, A, B⟩ := forms_deriv e h hv
  have dc : HasDerivAt (fun s ↦ 1 + dot (P s).1 (P s).2) (changeC (P 0) d) 0 :=
    (derivDot (derivFst h) (derivSnd h)).const_add 1
  have M := sym_deriv
    (a := fun s w ↦ nuX (P s) w - nuY (P s) w)
    (b := fun s w ↦ rhoX e (P s) w - rhoY e (P s) w) (U := U) (V := V)
    (fun w ↦ dNuX (P 0) d w - dNuY (P 0) d w) (fun w ↦ rhoX e d w - rhoY e d w)
    (x.sub y) (X.sub Y) (a.sub b) (A.sub B)
  have N := sym_deriv (a := fun s ↦ nuX (P s)) (b := fun s ↦ rhoY e (P s))
    (U := U) (V := V) (dNuX (P 0) d) (rhoY e d) x X b B
  have R := sym_deriv (a := fun s ↦ nuY (P s)) (b := fun s ↦ rhoX e (P s))
    (U := U) (V := V) (dNuY (P 0) d) (rhoX e d) y Y a A
  exact ((dc.mul M).sub N).sub R

theorem firstTensor_deriv {P U V : ℝ → E} {d : E}
    (h : HasDerivAt P d 0) (hu : radialRate (P 0) U) (hv : radialRate (P 0) V) :
    HasDerivAt (fun s ↦ firstTensor (P s) (U s) (V s))
      (dLabel eA (P 0) d (U 0) (V 0) +
        dLabel eB (iota (P 0)) (iota d) (iota (U 0)) (iota (V 0))) 0 :=
  (label_deriv eA h hu hv).add (label_deriv eB (iota_deriv h) (iota_rate hu) (iota_rate hv))

end Hopf.Ambient.Deformation
