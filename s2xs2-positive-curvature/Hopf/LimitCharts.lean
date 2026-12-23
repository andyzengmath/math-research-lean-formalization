import Hopf.LimitChange
import Hopf.CheegerRecenter

/-!
# Action of a diffeomorphism on frames and tangent charts
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Normal (Space)

variable {f g : E → E} (h : Change f g) {p : E}

def Change.frame (h : Change f g) (x : Frame ℝ) : Frame ℝ where
  p := f x.p
  u := fderiv ℝ f x.p x.u
  v := fderiv ℝ f x.p x.v
  hp := h.map x.hp
  hu := h.tangent x.hp x.hu
  hv := h.tangent x.hp x.hv
  independent := by
    intro a b e
    change a • fderiv ℝ f x.p x.u + b • fderiv ℝ f x.p x.v = 0 at e
    have d := congrArg (fderiv ℝ g (f x.p)) e
    rw [map_add,map_smul,map_smul,h.cancel x.hp x.hu,h.cancel x.hp x.hv,map_zero] at d
    exact x.independent _ _ d

theorem Change.reflect_plane {x y : Frame ℝ} (e : plane (h.frame x) = plane (h.frame y)) :
    plane x = plane y := by
  obtain ⟨hp,a,b,c,d,hne,hu,hv⟩ := plane_eq_iff.mp e
  change f x.p = f y.p at hp
  refine plane_eq_iff.mpr ⟨h.inj x.hp y.hp hp,a,b,c,d,hne,?_,?_⟩
  · have eq := congrArg (fderiv ℝ g (f x.p)) hu
    dsimp only [Change.frame] at eq
    rw [h.cancel x.hp x.hu,hp,map_add,map_smul,map_smul,h.cancel y.hp y.hu,
      h.cancel y.hp y.hv] at eq
    exact eq
  · have eq := congrArg (fderiv ℝ g (f x.p)) hv
    dsimp only [Change.frame] at eq
    rw [h.cancel x.hp x.hv,hp,map_add,map_smul,map_smul,h.cancel y.hp y.hu,
      h.cancel y.hp y.hv] at eq
    exact eq

/-- In actual four-dimensional charts the map has an invertible derivative,
acting on tangent vectors by the ambient differential. -/
theorem Change.chart (h : Change f g) (hp : unitSphereProduct p)
    (B : TangentBasis p) (C : TangentBasis (f p)) :
    let F := localCoordinates C ∘ f ∘ localPoint B
    F 0 = 0 ∧ (fderiv ℝ F 0).IsInvertible ∧
      ∀ᶠ z in 𝓝 (0 : Space), ContDiffAt ℝ ∞ F z ∧
        localPoint C (F z) = f (localPoint B z) ∧
        ∀ v, fderiv ℝ (localPoint C) (F z) (fderiv ℝ F z v) =
          fderiv ℝ f (localPoint B z) (fderiv ℝ (localPoint B) z v) := by
  let F := localCoordinates C ∘ f ∘ localPoint B
  let q := f p
  have hq := h.map hp
  have hd (z : Space) : ContDiffAt ℝ ∞ (f ∘ localPoint B) z :=
    (h.smooth _ (localPoint_unit B hp z)).comp z (smooth_localPoint B).contDiffAt
  have h₀ : chartPatch q q := by
    change chartPatch (f p) (f p)
    norm_num [chartPatch,hq.1,hq.2]
  have hv : ∀ᶠ z in 𝓝 (0 : Space), chartPatch q (f (localPoint B z)) := by
    have hu : Tendsto (f ∘ localPoint B) (𝓝 0) (𝓝 q) := by
      simpa only [Function.comp_apply,localPoint_zero,q] using (hd 0).continuousAt.tendsto
    exact hu.eventually ((isOpen_chartPatch q).eventually_mem h₀)
  have he : localPoint C ∘ F =ᶠ[𝓝 0] f ∘ localPoint B :=
    hv.mono fun z hz ↦ localPoint_localCoordinates C hq (h.map (localPoint_unit B hp z)) hz
  have hs : ∀ᶠ z in 𝓝 (0 : Space), ContDiffAt ℝ ∞ F z :=
    hv.mono fun z hz ↦ (smooth_localCoordinates C hz).comp z (hd z)
  have hj : ∀ᶠ z in 𝓝 (0 : Space), ∀ v,
      fderiv ℝ (localPoint C) (F z) (fderiv ℝ F z v) =
        fderiv ℝ f (localPoint B z) (fderiv ℝ (localPoint B) z v) := by
    filter_upwards [hs,he.eventuallyEq_nhds] with z hz hz'
    have j := hz'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ ((smooth_localPoint C).differentiable (by simp) _)
      (hz.differentiableAt (by simp)), fderiv_comp _ (h.differential
        (localPoint_unit B hp z)).differentiableAt
      ((smooth_localPoint B).differentiable (by simp) _)] at j
    exact fun v ↦ DFunLike.congr_fun j v
  refine ⟨by simp [localCoordinates_center C hq],?_,hs.and (he.and hj)⟩
  let D := fderiv ℝ F 0
  have hi : Function.Injective D := by
    intro u v e
    have a := congrArg (fderiv ℝ (localPoint C) (F 0)) e
    dsimp only [D] at a
    rw [hj.self_of_nhds,hj.self_of_nhds,localPoint_zero,localPoint_fderiv_zero] at a
    have b := congrArg (fderiv ℝ g (f p)) a
    rw [h.cancel hp (B.tangent _),h.cancel hp (B.tangent _)] at b
    simpa only [B.left] using congrArg B.recover b
  let i := LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hi rfl
  exact ⟨i.toContinuousLinearEquiv, rfl⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
