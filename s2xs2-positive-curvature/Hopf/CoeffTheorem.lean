import Hopf.CoeffFormula
import Hopf.RemarkTheorem

/-!
# Both auxiliary deformations in Remark 3.2
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The two formulas hold on every normal disk, including the two collinear
loci. Only the proof of the interior identities uses a graph complement. -/
theorem auxiliary_coefficients {b : ℝ} (hb : Window directions b) (z : Axes) :
    schur (normal hb (fixedArea wulle)) z = paired wulleWeight z.val ∧
    schur (normal hb (third direct)) z = paired directWeight z.val ∧
    1/48 * tiltSq z.val ≤ schur (normal hb (fixedArea wulle)) z ∧
    1/4 * tiltSq z.val ≤ schur (normal hb (third direct)) z := by
  obtain ⟨_,hw,hv⟩ := wulle_regular.radius
  obtain ⟨_,hl,hu⟩ := direct_regular.radius
  have h₁ := (schur_window hb hw (fixedArea wulle) z).trans
    (congrFun (wulle_data wulle_formula hw hv).formula z)
  have h₂ := (schur_window hb hl (third direct) z).trans
    (congrFun (direct_data li_petersen_formula hl hu).formula z)
  exact ⟨h₁,h₂,(wulle_lower z.property).trans_eq h₁.symm,
    (direct_lower z.property).trans_eq h₂.symm⟩

/-- Both applications with the two coefficient calculations supplied internally. -/
theorem remark32 :
    ∃ (b : ℝ) (hb : Window directions b), Valid wulle b ∧ Valid direct b ∧
      Conclusion hb (secOf wulle) (fixedArea wulle) (fun z ↦ paired wulleWeight z.val) (1/48) ∧
      Conclusion hb (secOf direct) (third direct) (fun z ↦ paired directWeight z.val) (1/4) :=
  remark wulle_formula li_petersen_formula

end Hopf.Ambient.Reduction.Auxiliary
