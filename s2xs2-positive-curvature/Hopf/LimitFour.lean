import Hopf.LimitSmooth
import Hopf.CheegerTangentChart
import Hopf.TubeCalculus

/-!
# Four nearby squared distances as local coordinates
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem select_four {I : Type} (D : I → Module.Dual ℝ Normal.Space)
    (h : ∀ v, (∀ j, D j v = 0) → v = 0) :
    ∃ a : Fin 4 → I, ∀ v, (∀ i, D (a i) v = 0) → v = 0 := by
  classical
  let W := Submodule.span ℝ (range D)
  have hz : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact h v fun j ↦ (Submodule.mem_dualCoannihilator v).mp hv _
      (Submodule.subset_span (mem_range_self j))
  have hW : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hz,
      Submodule.dualAnnihilator_bot]
  obtain ⟨κ, a, _, ha, hi⟩ := exists_linearIndependent' ℝ D
  let b := Module.Basis.mk hi (ha.trans hW).ge
  have : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = 4 := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
    norm_num [Normal.Space, Surface.Param, Module.finrank_prod]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨a ∘ e.symm, fun v hv ↦ h v fun j ↦ ?_⟩
  have he : Module.Dual.eval ℝ Normal.Space v = 0 := by
    apply b.ext
    intro i
    simpa [b, Function.comp_apply] using hv (e i)
  exact LinearMap.congr_fun he (D j)

/-- Four squared distances to centers in any prescribed neighborhood recover
the stereographic coordinates smoothly near the base point. -/
theorem LogAt.four_centers {s : ℝ} {p : E} {L : E → E → E}
    (hL : LogAt s p L) (hs : 0 ≤ s) (hp : unitSphereProduct p)
    (B : TangentBasis p) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ y : Fin 4 → E, (∀ i, y i ∈ U ∧ unitSphereProduct (y i)) ∧
      let Q := fun x : Normal.Space ↦ fun i : Fin 4 ↦
        distance (metric s) (y i) (localPoint B x) ^ 2
      Tube.SmoothNear Q 0 ∧ Function.Injective (fderiv ℝ Q 0) ∧
        ∃ R : (Fin 4 → ℝ) → Normal.Space, Tube.SmoothNear R (Q 0) ∧
          ∀ᶠ x in 𝓝 0, R (Q x) = x := by
  let P (y : E) := y ∈ U ∧ Tube.SmoothNear (square s L y) p ∧
    ∀ᶠ z in 𝓝 p, unitSphereProduct y → unitSphereProduct z →
      distance (metric s) y z ^ 2 = square s L y z
  have hP : ∀ᶠ y in 𝓝 p, P y := by
    filter_upwards [hU, hL.square_near hs] with y hy hys
    exact ⟨hy, hys⟩
  let C := {y : E // unitSphereProduct y ∧ P y}
  let D (j : C) := (fderiv ℝ (square s L j.val) p).comp B.embed
  obtain ⟨a, ha⟩ := select_four (fun j ↦ (D j).toLinearMap) (by
    intro v hv
    by_contra hne
    have hv' : B.embed v ≠ 0 := by
      intro he
      exact hne (by rw [← B.left v, he, map_zero])
    obtain ⟨y, hy, hPy, _, hd⟩ := hL.separates hs hp (B.tangent v) hv' hP
    exact hd (hv ⟨y, hy, hPy⟩))
  let y (i : Fin 4) : E := (a i).val
  let Q (x : Normal.Space) (i : Fin 4) := distance (metric s) (y i) (localPoint B x) ^ 2
  refine ⟨y, fun i ↦ ⟨(a i).property.2.1, (a i).property.1⟩, ?_⟩
  have ht : Tendsto (localPoint B) (𝓝 0) (𝓝 p) := by
    simpa using (smooth_localPoint B).continuous.tendsto (0 : Normal.Space)
  have near (i : Fin 4) : (fun x ↦ Q x i) =ᶠ[𝓝 0] square s L (y i) ∘ localPoint B :=
    (ht.eventually (a i).property.2.2.2).mono fun x hx ↦
      hx (a i).property.1 (localPoint_unit B hp x)
  have smooth (i : Fin 4) : Tube.SmoothNear (fun x ↦ Q x i) 0 := by
    filter_upwards [ht.eventually (a i).property.2.2.1, (near i).eventually_nhds] with x hx he
    exact (hx.comp x (smooth_localPoint B).contDiffAt).congr_of_eventuallyEq he
  have hQ : Tube.SmoothNear Q 0 :=
    (eventually_all.mpr smooth).mono fun _ hx ↦ contDiffAt_pi.mpr hx
  have chartD : HasFDerivAt (localPoint B) B.embed 0 := by
    rw [← localPoint_fderiv_zero]
    exact ((smooth_localPoint B).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt Q (ContinuousLinearMap.pi (fun i ↦ D (a i))) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    have dy : HasFDerivAt (square s L (y i)) (fderiv ℝ (square s L (y i)) p)
        (localPoint B 0) := by
      rw [localPoint_zero]
      exact ((a i).property.2.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact (dy.comp 0 chartD).congr_of_eventuallyEq (near i)
  have inj : Function.Injective (fderiv ℝ Q 0) := by
    rw [hd.fderiv]
    intro u v huv
    apply sub_eq_zero.mp
    apply ha (u - v)
    intro i
    exact (map_sub (D (a i)) u v).trans (sub_eq_zero.mpr (congrFun huv i))
  obtain ⟨R, hR, left, _⟩ :=
    Reduction.smooth_recovery (a := 0) (f := id) (H := Q) hQ inj (by simp)
  exact ⟨hQ, inj, R, hR, left⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
