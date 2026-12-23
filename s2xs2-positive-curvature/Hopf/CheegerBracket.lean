import Hopf.CheegerBundle
import Hopf.CheegerAreas

/-!
# The vertical bracket of the basic extensions

In (z,S) coordinates the basic fields have constant first component.
Differentiating their group components gives the twist, including the sign
from writing the group coordinate as the inverse rotation.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

abbrev ProductChart := E × End3

private def generator : Vec →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap {
    toFun := infinitesimal
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro x
      change cross (u + v) x = cross u x + cross v x
      ext <;> simp [cross] <;> ring
    map_smul' := by
      intro a v
      apply ContinuousLinearMap.ext
      intro x
      change cross (a • v) x = a • cross v x
      ext <;> simp [cross, smul_eq_mul] <;> ring }

def basic (t : ℝ) (p u : E) (q : ProductChart) : ProductChart :=
  (u, q.2.comp (generator (-omega (lifted t p) u q.1)))

theorem basic_smooth {t : ℝ} (ht : 0 ≤ t) (p u : E) : ContDiff ℝ ∞ (basic t p u) := by
  have hw : ContDiff ℝ ∞ (omega (lifted t p) u) := (lifted_smooth ht p u).snd
  exact contDiff_const.prodMk
    (contDiff_snd.clm_comp (generator.contDiff.comp (hw.comp contDiff_fst).neg))

private theorem basic_d {t : ℝ} (ht : 0 ≤ t) (p v : E) (q d : ProductChart) :
    let a := omega (lifted t p) v
    fderiv ℝ (basic t p v) q d =
      (0, q.2.comp (generator (-(fderiv ℝ a q.1 d.1))) + d.2.comp (generator (-a q.1))) := by
  let a := omega (lifted t p) v
  have hw : ContDiff ℝ ∞ a := (lifted_smooth ht p v).snd
  have da := ((hw.differentiable (by simp) q.1).hasFDerivAt.comp q
    (ContinuousLinearMap.fst ℝ E End3).hasFDerivAt).neg
  have dg := generator.hasFDerivAt.comp q da
  have h := (hasFDerivAt_const v q (𝕜 := ℝ)).prodMk
    ((ContinuousLinearMap.snd ℝ E End3).hasFDerivAt.clm_comp dg)
  exact DFunLike.congr_fun h.fderiv d

def basicBracket (t : ℝ) (p u v : E) (q : ProductChart) : ProductChart :=
  fderiv ℝ (basic t p v) q (basic t p u q) - fderiv ℝ (basic t p u) q (basic t p v q)

private theorem angular_bracket (S : End3) (a b c d : Vec) :
    S.comp (generator (-c)) + (S.comp (generator (-a))).comp (generator (-b)) -
      (S.comp (generator (-d)) + (S.comp (generator (-b))).comp (generator (-a))) =
    S.comp (generator (-(c - d - cross a b))) := by
  apply ContinuousLinearMap.ext
  intro x
  change S (cross (-c) x) + S (cross (-a) (cross (-b) x)) -
    (S (cross (-d) x) + S (cross (-b) (cross (-a) x))) =
      S (cross (-(c - d - cross a b)) x)
  rw [← map_add, ← map_add, ← map_sub]
  congr 1
  ext <;> simp [cross] <;> ring

theorem bracket_chart {t : ℝ} (ht : 0 ≤ t) (p u v : E) (q : ProductChart) :
    let Y := lifted t p
    let b := twist (omega Y u) (omega Y v) u v q.1
    basicBracket t p u v q = (0, q.2.comp (infinitesimal (-b))) := by
  dsimp only [basicBracket]
  rw [basic_d ht, basic_d ht]
  exact Prod.ext (sub_self _) (angular_bracket _ _ _ _ _)

/-- At the identity, the bracket is vertical and its angular part is the computed twist. -/
theorem bracket_identity {t : ℝ} (ht : 0 < t) (x : Frame ℝ) :
    let I := ContinuousLinearMap.id ℝ Vec
    let w := -rotation t x
    basicBracket t x.p x.u x.v (0, I) = (0, infinitesimal w) ∧
      sourceVelocity x.p 0 I 0 w = vertical x.p (rotation t x) ∧
      upstairs t (sourceVelocity x.p 0 I 0 w) (sourceVelocity x.p 0 I 0 w) = correction t x := by
  refine ⟨bracket_chart ht.le _ _ _ _, source_vertical _ _, ?_⟩
  rw [source_vertical]
  rfl

end Hopf.Ambient.Cheeger.Parametric
