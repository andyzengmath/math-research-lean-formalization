import Hopf.RemarkInputs

/-!
# The two applications after Theorem II
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

variable {b : ℝ}

theorem wulle_data (hf : WulleFormula) (hb : Window directions b) (hv : Valid wulle b) :
    Data hb (fixedArea wulle) (fun z ↦ paired wulleWeight z.val) (1/48) := by
  have h := (wulle_regular.fixed hv hb.size).1
  have h₁ := wulle_path.first_fixed hv hb.size
  refine ⟨h,h₁,?_,by norm_num,fun z ↦ wulle_lower z.property,fun _ ↦ paired_zero _,
    wulle_path.fixed_stationary hb hv⟩
  apply extend_schur hb h h₁ _ wulle_continuous
  intro z hi
  obtain ⟨ha,hb'⟩ := wulle_projection_lengths z.property
  unfold WulleFormula at hf
  rw [hf.on_window hb z hi,paired]
  dsimp only
  rw [ha,hb']
  ring

theorem direct_data (hf : LiPetersenFormula) (hb : Window directions b) (hv : Valid direct b) :
    Data hb (third direct) (fun z ↦ paired directWeight z.val) (1/4) := by
  have h := (direct_regular.divided hv).1
  have h₁ := direct_path.first_third hv hb.size
  exact ⟨h,h₁,extend_schur hb h h₁ _ direct_continuous (InteriorFormula.on_window hf hb),
    by norm_num,fun z ↦ direct_lower z.property,fun _ ↦ paired_zero _,
    direct_path.third_stationary hb hv⟩

/-- The two external pointwise coefficient formulas suffice. The conclusions concern
sectional curvature on all unoriented planes for both signs of the path parameter. -/
theorem remark (hw : WulleFormula) (hl : LiPetersenFormula) :
    ∃ (b : ℝ) (hb : Window directions b), Valid wulle b ∧ Valid direct b ∧
      Conclusion hb (secOf wulle) (fixedArea wulle) (fun z ↦ paired wulleWeight z.val) (1/48) ∧
      Conclusion hb (secOf direct) (third direct) (fun z ↦ paired directWeight z.val) (1/4) := by
  obtain ⟨d,hd,hv⟩ := wulle_regular.radius
  obtain ⟨r,hr,hu⟩ := direct_regular.positive
  let b := min d r
  have hb : Window directions b :=
    ⟨lt_min hd.size hr,fun t ht ↦ hd.metric t (lt_min_iff.mp ht).1,
      fun z v hv ↦ hd.valid z v (lt_min_iff.mp hv).1⟩
  have hv' : Valid wulle b := fun t ht ↦ hv t (lt_min_iff.mp ht).1
  have hu' : Valid direct b := fun t ht ↦ hu t (lt_min_iff.mp ht).2
  exact ⟨b,hb,hv',hu',
    (wulle_data hw hb hv').conclusion (wulle_regular.fixed hv' hb.size).2,
    (direct_data hl hb hu').conclusion (direct_regular.divided hu').2⟩

end Hopf.Ambient.Reduction.Auxiliary
