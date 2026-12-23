import Hopf.LimitCharts
import Hopf.LimitSection
import Hopf.LimitRound

/-!
# Transport of the multiplicity locus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Normal (Space)

variable {f g : E → E} {s t c : ℝ} {p : E}

theorem Pulls.curvature (e : Pulls (metric s) (metric t) c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 < c) (x : Frame ℝ) :
    Parametric.curvature s (plane x) = c * Parametric.curvature t (plane (h.frame x)) := by
  obtain ⟨B⟩ := tangent_basis x.hp
  obtain ⟨C⟩ := tangent_basis (h.map x.hp)
  let F := localCoordinates C ∘ f ∘ localPoint B
  let M := chartForm (metric s) B
  let N := chartForm (metric t) C
  obtain ⟨hz,hinv,hf⟩ := h.chart x.hp B C
  have hq := h.map x.hp
  have he : ∀ᶠ z in 𝓝 (0 : Space), ∀ u v,
      N (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) = c * M z u v := by
    filter_upwards [hf] with z h₁
    intro u v
    dsimp only [M,N]
    rw [chartForm_apply, chartForm_apply]
    have h₂ := h₁.2.2 u
    have h₃ := h₁.2.2 v
    change fderiv ℝ (localPoint C) (F z) (fderiv ℝ F z u) = _ at h₂
    change fderiv ℝ (localPoint C) (F z) (fderiv ℝ F z v) = _ at h₃
    rw [h₂,h₃,show localPoint C (F z) = _ from h₁.2.1]
    exact e _ (localPoint_unit B x.hp z) _ _
      (localPoint_fderiv_tangent B x.hp z _) (localPoint_fderiv_tangent B x.hp z _)
  have hm := cheeger_metric hs
  have hn := cheeger_metric ht
  have r := scaled_section (M := M) (N := N) (f := F) (p := 0) hc
    (chartForm_smooth B x.hp hm.smooth) (chartForm_smooth C hq hn.smooth)
    (hf.mono fun _ h ↦ h.1) (chartForm_symmetric C hq hn.symmetric)
    (chartForm_invertible B x.hp hm.positive) (chartForm_invertible C hq hn.positive)
    hinv he (B.recover x.u) (B.recover x.v)
  have hd (w : E) (hw : tangentAt x.p w) :
      fderiv ℝ (localPoint C) (F 0) (fderiv ℝ F 0 (B.recover w)) = fderiv ℝ f x.p w := by
    have i := hf.self_of_nhds.2.2 (B.recover w)
    rw [localPoint_zero, localPoint_fderiv_zero, B.right hw] at i
    exact i
  have h₀ : localPoint C (F 0) = (h.frame x).p := by
    change F 0 = 0 at hz
    rw [hz,localPoint_zero]
    rfl
  rw [curvature_in_chart hs x B,cheeger_local ht C hq _ h₀ (hd _ x.hu) (hd _ x.hv)]
  change 2 * localSection M _ _ _ = _
  rw [r]
  ring

theorem Pulls.multiple (e : Pulls (metric s) (metric t) c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 < c) (hm : Multiple s p) : Multiple t (f p) := by
  obtain ⟨P,Q,a,b,hn,hP,hQ⟩ := hm
  obtain ⟨x,rfl⟩ := plane_surjective P
  obtain ⟨y,rfl⟩ := plane_surjective Q
  have he (z : Frame ℝ) (hz : Parametric.curvature s (plane z) = 0) :
      Parametric.curvature t (plane (h.frame z)) = 0 :=
    (mul_eq_zero.mp ((e.curvature h hs ht hc z).symm.trans hz)).resolve_left hc.ne'
  exact ⟨_,_,congrArg f a,congrArg f b, fun eq ↦ hn (h.reflect_plane eq),he x hP,he y hQ⟩

theorem Pulls.diagonal (e : Pulls (metric s) (metric t) c f) (h : Change f g)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hp : unitSphereProduct p) (hd : Diagonal p) :
    Diagonal (f p) :=
  (multiple_pos ht (h.map hp)).mp (e.multiple h hs.le ht.le hc ((multiple_pos hs hp).mpr hd))

theorem no_product_pullback (e : Pulls (metric 0) (metric t) c f) (h : Change f g)
    (ht : 0 < t) (hc : 0 < c) : False := by
  let p : E := (eA,eB)
  have hp : unitSphereProduct p := by norm_num [p,eA,eB,unitSphereProduct,dot]
  have hm := e.multiple h le_rfl ht.le hc (multiple_zero (h.swap.map hp))
  rw [h.swap.left hp] at hm
  have hd := (multiple_pos ht hp).mp hm
  norm_num [Diagonal,p,eA,eB] at hd

end Hopf.Ambient.Cheeger.Parametric.Comparison
