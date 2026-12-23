import Hopf.LimitMotion
import Hopf.LimitRadial
import Hopf.LimitAffine

/-!
# Transport of straight lines on the flat tori
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {t s c : ℝ} {f g : E → E} {p v : E} {m n : Vec}

theorem Scales.radial (he : Scales s t c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : unitSphereProduct p) (hv : tangentAt p v) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      f (shoot s p (r • v)) = shoot t (f p) (r • fderiv ℝ f p v) := by
  obtain ⟨w,hw,hd,hx,hu,hr,hv'⟩ := he.radial_data h hs ht hp hv
  filter_upwards [hx,radial_rigidity ht (h.map hp) hw hd hu hr hv'] with r e₁ e₂
  rw [e₁,e₂]

theorem angular_follows (ht : 0 ≤ t) (hp : unitSphereProduct p) (ha : aligned m p)
    (a b : ℝ) : Follows t (angularLine p m a b) := by
  intro r
  obtain ⟨hu,hv⟩ := angular_valid hp ha a b r
  filter_upwards with s
  rw [angular_shift,(angular_deriv _ _ _ _ _).deriv,angular_shoot ht hu hv]

theorem Scales.carries (he : Scales s t c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {X : ℝ → E}
    (hX : ∀ r, unitSphereProduct (X r)) (hd : Differentiable ℝ X) (hf : Follows s X) :
    Follows t (f ∘ X) := by
  intro r
  have hv := curve_tangent (Eventually.of_forall hX) (hd r).hasDerivAt
  have h₁ := he.radial h hs ht (hX r) hv
  have h₂ := (h.differential (hX r)).comp_hasDerivAt r (hd r).hasDerivAt
  filter_upwards [hf r,h₁] with u hu h₃
  rw [h₂.deriv,Function.comp_apply,hu]
  exact h₃

theorem Scales.lines (he : Scales s t c f) (h : Change f g) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : unitSphereProduct p) (ha : aligned m p) (hb : aligned n (f p))
    {a b d e : ℝ} (hv : fderiv ℝ f p (torusVector p m a b) = torusVector (f p) n d e) :
    f ∘ angularLine p m a b = angularLine (f p) n d e := by
  have hx (r : ℝ) := (angular_valid hp ha a b r).1
  have hd := angular_smooth p m a b
  have hy : ContDiff ℝ ∞ (f ∘ angularLine p m a b) :=
    contDiff_iff_contDiffAt.mpr fun r ↦ (h.smooth _ (hx r)).comp r hd.contDiffAt
  refine same_path hy (angular_smooth _ _ _ _)
    (he.carries h hs ht hx (hd.differentiable (by simp)) (angular_follows hs hp ha a b))
    (angular_follows ht (h.map hp) hb d e) (by simp [angular_zero]) ?_
  have de := (h.differential (hx 0)).comp_hasDerivAt (0 : ℝ) (angular_deriv p m a b 0)
  rw [de.deriv,(angular_deriv _ _ _ _ _).deriv,angular_zero,angular_zero,hv]

end Hopf.Ambient.Cheeger.Parametric.Comparison
