import Hopf.LimitExponential
import Hopf.ProfileLocalInverse

/-!
# Joint local inverse of the Cheeger exponential
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

theorem inverse_chart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X} {x : X} (hf : Tube.SmoothNear f x)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ R : X → X, Tube.SmoothNear R (f x) ∧
      (∀ᶠ y in 𝓝 x, R (f y) = y) ∧ ∀ᶠ y in 𝓝 (f x), f (R y) = y := by
  have hj : Function.Surjective (fderiv ℝ f x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hj)
  have h : HasFDerivAt f L.toContinuousLinearMap x :=
    (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hn := hf.self_of_nhds.hasStrictFDerivAt h (by simp)
  exact Reduction.smooth_recovery (H := id) (f := f) hf hi hn.map_nhds_eq_of_equiv.ge

/-- A smooth logarithm near the indicated diagonal point. Only the two local
inverse identities are required. -/
structure LogAt (t : ℝ) (p : E) (L : E → E → E) : Prop where
  smooth : Tube.SmoothNear (Function.uncurry L) (p,p)
  left : ∀ᶠ z : E × E in 𝓝 (p,0), L z.1 (shoot t z.1 z.2) = z.2
  right : ∀ᶠ z : E × E in 𝓝 (p,p), shoot t z.1 (L z.1 z.2) = z.2

variable {t : ℝ} {p : E} {L : E → E → E}

theorem log_exists (ht : 0 ≤ t) (hp : unitSphereProduct p) :
    ∃ L, LogAt t p L := by
  let F (z : E × E) := (z.1,shoot t z.1 z.2)
  have hF : Tube.SmoothNear F (p,0) :=
    Eventually.of_forall fun z ↦ contDiffAt_fst.prodMk
      (shoot_smooth ht contDiffAt_fst contDiffAt_snd)
  have h := (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hi : Function.Injective (fderiv ℝ F (p,0)) := by
    apply (LinearMap.ker_eq_bot (f := (fderiv ℝ F (p,0)).toLinearMap)).mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h₀
    change fderiv ℝ F (p,0) (u,v) = 0 at h₀
    have fst : u = 0 := by
      have e := DFunLike.congr_fun (h.fst.unique
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt) (u,v)
      rw [ContinuousLinearMap.comp_apply,h₀,map_zero] at e
      exact e.symm
    subst u
    have e := (h.snd.comp (0 : E) (hasFDerivAt_prodMk_right p (0 : E))).fderiv
    change fderiv ℝ (shoot t p) 0 = _ at e
    rw [shoot_deriv_zero ht hp] at e
    have he := DFunLike.congr_fun e v
    change v = (fderiv ℝ F (p,0) (0,v)).2 at he
    rw [h₀] at he
    exact Prod.ext rfl he
  obtain ⟨R,hs,hl,hr⟩ := inverse_chart hF hi
  have eq : F (p,0) = (p,p) := Prod.ext rfl (shoot_zero t p)
  rw [eq] at hs hr
  refine ⟨fun x y ↦ (R (x,y)).2, hs.mono (fun _ h ↦ h.snd),
    hl.mono (fun _ h ↦ congrArg Prod.snd h), ?_⟩
  filter_upwards [hr] with z hz
  have hv : (R z).1 = z.1 := by exact (congrArg Prod.fst hz : (F (R z)).1 = z.1)
  change shoot t z.1 (R z).2 = z.2
  have hq : shoot t (R z).1 (R z).2 = z.2 := congrArg Prod.snd hz
  rwa [hv] at hq

theorem LogAt.zero (h : LogAt t p L) : L p p = 0 := by
  simpa using h.left.self_of_nhds

theorem LogAt.diagonal (h : LogAt t p L) : ∀ᶠ x in 𝓝 p, L x x = 0 := by
  have le : Tendsto (fun x : E ↦ (x,(0 : E))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [le.eventually h.left] with x hx
  simpa using hx

theorem LogAt.tangent (h : LogAt t p L) (ht : 0 ≤ t) :
    ∀ᶠ z : E × E in 𝓝 (p,p), unitSphereProduct z.1 → unitSphereProduct z.2 →
      tangentAt z.1 (L z.1 z.2) := by
  have hl : Tendsto (Function.uncurry L) (𝓝 (p,p)) (𝓝 0) := by
    simpa [ContinuousAt, h.zero] using h.smooth.self_of_nhds.continuousAt
  filter_upwards [h.right,
    (continuousAt_fst.tendsto.prodMk_nhds hl).eventually (shoot_detects ht p)] with z hr hz
  intro h₁ h₂
  exact hz h₁ (show unitSphereProduct (shoot t z.1 (L z.1 z.2)) from hr.symm ▸ h₂)

theorem LogAt.center (h : LogAt t p L) (ht : 0 ≤ t) (hp : unitSphereProduct p) :
    fderiv ℝ (L p) p = ContinuousLinearMap.id ℝ E := by
  have hl : ContDiffAt ℝ ∞ (L p) p :=
    h.smooth.self_of_nhds.comp p (f := fun z ↦ (p,z)) (by fun_prop)
  have hf : ContDiffAt ℝ ∞ (shoot t p) 0 := shoot_smooth ht contDiffAt_const contDiffAt_id
  have hu : Tendsto (fun v : E ↦ (p,v)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : L p ∘ shoot t p =ᶠ[𝓝 0] id := hu.eventually h.left
  have h₁ := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [shoot_zero]; exact hl.differentiableAt (by simp))
    (hf.differentiableAt (by simp)), shoot_zero, shoot_deriv_zero ht hp] at h₁
  simpa using h₁

end Hopf.Ambient.Cheeger.Parametric.Comparison
