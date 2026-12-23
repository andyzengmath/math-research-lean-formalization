import Hopf.ArticleShearMap
import Hopf.CheegerAtlas
import Hopf.Sheared

/-!
# Smoothness of the plane shear

Each normalized chart expresses the image plane by the sheared generators followed by
normalization in the target chart. Both directions vary smoothly with the parameter.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric

/-- Joint smoothness in the parameter and in every pair of normalized plane charts. -/
def SmoothPlaneFamily (F : ℝ → Plane → Plane) : Prop :=
  ∀ (r : ℝ), |r| < 1 → ∀ (P : Plane) (A B : Probe),
    P ∈ domain A → F r P ∈ domain B →
    ∃ V : ℝ × Columns → Columns, ContDiffAt ℝ ∞ V (r, coordinates A P) ∧
      ∀ᶠ z in 𝓝 (r, coordinates A P), ∀ Q ∈ domain A, coordinates A Q = z.2 →
        F z.1 Q ∈ domain B ∧ coordinates B (F z.1 Q) = V z

private def shearColumns (s : ℝ → E → ℝ) (z : ℝ × Columns) : Columns :=
  let q := z.2
  (q.1, shear q.1 (s z.1 q.1) q.2.1, shear q.1 (s z.1 q.1) q.2.2)

private theorem planeShearBy_smooth (s : ℝ → E → ℝ)
    (hn : ∀ r : ℝ, |r| < 1 → ∀ x : Frame ℝ, 1 - s r x.p * lam x.p (L x.p) ≠ 0)
    (hs : ∀ r : ℝ, |r| < 1 → ∀ x : Frame ℝ,
      ContDiffAt ℝ ∞ (fun z : ℝ × Columns ↦ s z.1 z.2.1) (r, columns x)) :
    SmoothPlaneFamily (fun r ↦ planeShearBy (s r)) := by
  intro r hr P A B hA hB
  have imageFrame (t : ℝ) (ht : |t| < 1) (Q : Plane) (hQ : Q ∈ domain A) :
      ∃ y : Frame ℝ, plane y = planeShearBy (s t) Q ∧
        columns y = shearColumns s (t, coordinates A Q) := by
    obtain ⟨x, rfl, _, hx⟩ := coordinates_spec hQ
    obtain ⟨hp, hu, hv⟩ := phi_spec_of_ne _ x (hn t ht x)
    refine ⟨_, (planeShearBy_frame _ (hn t ht) x).symm, ?_⟩
    rw [← hx]
    exact Prod.ext hp (Prod.ext hu hv)
  obtain ⟨x, _, _, hx⟩ := coordinates_spec hA
  have hcoeff := hs r hr x
  rw [hx] at hcoeff
  have hT : ContDiffAt ℝ ∞ (shearColumns s) (r, coordinates A P) :=
    contDiffAt_snd.fst.prodMk
      ((smooth_shear contDiffAt_snd.fst hcoeff contDiffAt_snd.snd.fst).prodMk
        (smooth_shear contDiffAt_snd.fst hcoeff contDiffAt_snd.snd.snd))
  obtain ⟨y, hy, ey⟩ := imageFrame r hr P hA
  have hminor : minor B (shearColumns s (r, coordinates A P)) ≠ 0 := by
    rw [← ey, ← plane_domain, hy]
    exact hB
  refine ⟨normalize B ∘ shearColumns s, (normalize_smooth hminor).comp _ hT, ?_⟩
  have hm := ((minor_smooth B).continuous.continuousAt.comp hT.continuousAt).eventually_ne hminor
  have ht : ∀ᶠ z : ℝ × Columns in 𝓝 (r, coordinates A P), |z.1| < 1 :=
    continuousAt_fst.abs.eventually_lt continuousAt_const hr
  filter_upwards [ht, hm] with z hz hm
  intro Q hQ eq
  obtain ⟨y, hy, ey⟩ := imageFrame z.1 hz Q hQ
  rw [eq] at ey
  have hd : plane y ∈ domain B := (plane_domain B y).mpr (ey ▸ hm)
  rw [← hy]
  exact ⟨hd, (coordinates_frame hd).trans (congrArg (normalize B) ey)⟩

theorem planeShear_jointly_smooth : SmoothPlaneFamily planeShear :=
  planeShearBy_smooth (fun r _ ↦ r) (fun _ hr ↦ shearDen_ne hr) (fun _ _ _ ↦ contDiffAt_fst)

theorem planeUnshear_jointly_smooth : SmoothPlaneFamily planeUnshear := by
  apply planeShearBy_smooth (fun r p ↦ inverseParam p r) (fun _ hr ↦ inverseShearDen_ne hr)
  intro r hr x
  have hd := shearDen_ne hr x
  simp only [inverseParam, lam_L] at hd ⊢
  fun_prop (disch := exact hd)

/-- Smoothness of a single map in each pair of overlapping normalized charts. -/
def SmoothPlaneMap (F : Plane → Plane) : Prop :=
  ∀ (P : Plane) (A B : Probe), P ∈ domain A → F P ∈ domain B →
    ∃ V : Columns → Columns, ContDiffAt ℝ ∞ V (coordinates A P) ∧
      ∀ᶠ q in 𝓝 (coordinates A P), ∀ Q ∈ domain A, coordinates A Q = q →
        F Q ∈ domain B ∧ coordinates B (F Q) = V q

theorem SmoothPlaneFamily.smoothMap {F : ℝ → Plane → Plane} (h : SmoothPlaneFamily F)
    {r : ℝ} (hr : |r| < 1) : SmoothPlaneMap (F r) := by
  intro P A B hA hB
  obtain ⟨V, hV, hv⟩ := h r hr P A B hA hB
  have hi : ContDiffAt ℝ ∞ (fun q : Columns ↦ (r, q)) (coordinates A P) :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ⟨_, hV.comp _ hi, hi.continuousAt.eventually hv⟩

/-- Both directions of the shear equivalence are smooth in the normalized plane atlas. -/
theorem planeShear_diffeomorphism (r : ℝ) (hr : |r| < 1) :
    SmoothPlaneMap (planeShearEquiv r hr) ∧ SmoothPlaneMap (planeShearEquiv r hr).symm :=
  ⟨planeShear_jointly_smooth.smoothMap hr, planeUnshear_jointly_smooth.smoothMap hr⟩

/-- The coordinate criterion implies continuity for the quotient topology on planes. -/
theorem SmoothPlaneMap.continuous {F : Plane → Plane} (h : SmoothPlaneMap F) : Continuous F := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro P
  obtain ⟨A, hA⟩ := domain_cover P
  obtain ⟨B, hB⟩ := domain_cover (F P)
  obtain ⟨V, hV, hv⟩ := h P A B hA hB
  let g (Q : Plane) : domain B := if hQ : F Q ∈ domain B then ⟨F Q, hQ⟩ else ⟨F P, hB⟩
  have hd : ∀ᶠ Q in 𝓝 P, F Q ∈ domain B ∧ coordinates B (F Q) = V (coordinates A Q) := by
    filter_upwards [(domain_open A).eventually_mem hA, (coordinates_continuous hA).eventually hv]
      with Q hQ he using he Q hQ rfl
  have hg : ContinuousAt g P := by
    apply (chartHomeo B).isInducing.continuousAt_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (hV.continuousAt.comp (coordinates_continuous hA)).congr
    filter_upwards [hd] with Q hQ
    change V (coordinates A Q) = coordinates B (g Q).val
    simpa only [g, dite_eq_left hQ.1] using hQ.2.symm
  apply (continuous_subtypeVal.continuousAt.comp hg).congr
  filter_upwards [hd] with Q hQ
  simp only [Function.comp_apply, g, dite_eq_left hQ.1]

/-- The shear equivalence for the quotient topology on the plane bundle. -/
def planeShearHomeomorph (r : ℝ) (hr : |r| < 1) : Plane ≃ₜ Plane where
  toEquiv := planeShearEquiv r hr
  continuous_toFun := (planeShear_diffeomorphism r hr).1.continuous
  continuous_invFun := (planeShear_diffeomorphism r hr).2.continuous

end Hopf.Ambient.Article
