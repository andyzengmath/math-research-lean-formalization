import Hopf.CheegerTangentChart
import Hopf.Forms

/-!
# Pulling an ambient form back to stereographic coordinates

The chart differential identifies the coordinate velocities with the tangent
vectors at the image point. On chart overlaps the two pullbacks agree under
the differential of the transition.
-/

noncomputable section

open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal (Space)

variable {p q : E} (B : TangentBasis p)

theorem localPoint_fderiv_leftInverse (hp : unitSphereProduct p) (z : Space) :
    Function.LeftInverse (fderiv ℝ (localCoordinates B) (localPoint B z))
      (fderiv ℝ (localPoint B) z) := by
  have he : localCoordinates B ∘ localPoint B = id := funext (localCoordinates_localPoint B hp)
  have hc := (smooth_localCoordinates B (localPoint_mem_patch B hp z)).differentiableAt (by simp)
  have hd := (smooth_localPoint B).differentiable (by simp) z
  have h := fderiv_comp z hc hd
  rw [he, fderiv_id] at h
  exact fun v ↦ congrArg (fun L : Space →L[ℝ] Space ↦ L v) h.symm

theorem localPoint_fderiv_injective (hp : unitSphereProduct p) (z : Space) :
    Function.Injective (fderiv ℝ (localPoint B) z) :=
  (localPoint_fderiv_leftInverse B hp z).injective

theorem localPoint_fderiv_tangent (hp : unitSphereProduct p) (z u : Space) :
    tangentAt (localPoint B z) (fderiv ℝ (localPoint B) z u) := by
  have hc : ContDiffAt ℝ ∞ (chart p) (B.embed z) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := id) contDiffAt_id
  rw [show localPoint B = chart p ∘ B.embed from rfl, fderiv_comp z
    (hc.differentiableAt (by simp)) B.embed.differentiableAt, B.embed.fderiv]
  exact chart_fderiv_tangent p _ _ hp (B.tangent z) (B.tangent u)

/-- At every chart parameter the differential has exactly the four-dimensional tangent image. -/
theorem localPoint_fderiv_range (hp : unitSphereProduct p) (z : Space) :
    Set.range (fderiv ℝ (localPoint B) z) = {w | tangentAt (localPoint B z) w} := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact localPoint_fderiv_tangent B hp z u
  · intro hw
    obtain ⟨C⟩ := tangent_basis (localPoint_unit B hp z)
    let L := C.recover.comp (fderiv ℝ (localPoint B) z)
    have hi : Function.Injective L := by
      intro a b hab
      apply localPoint_fderiv_injective B hp z
      exact (C.right (localPoint_fderiv_tangent B hp z a)).symm.trans
        ((congrArg C.embed hab).trans (C.right (localPoint_fderiv_tangent B hp z b)))
    obtain ⟨v, hv⟩ := L.toLinearMap.surjective_of_injective hi (C.recover w)
    exact ⟨v, (C.right (localPoint_fderiv_tangent B hp z v)).symm.trans
      ((congrArg C.embed hv).trans (C.right hw))⟩

/-- Coordinate tensor obtained by applying the chart differential in both slots. -/
def chartForm (A : E → Form) {p : E} (B : TangentBasis p) : Normal.Tensor :=
  fun z ↦ (A (localPoint B z)).bilinearComp (fderiv ℝ (localPoint B) z)
    (fderiv ℝ (localPoint B) z)

theorem chartForm_apply (A : E → Form) (z u v : Space) :
    chartForm A B z u v =
      A (localPoint B z) (fderiv ℝ (localPoint B) z u) (fderiv ℝ (localPoint B) z v) := rfl

variable {A : E → Form}

theorem chartForm_positive (hp : unitSphereProduct p)
    (hA : ∀ y, unitSphereProduct y → Positive (A y)) (z u : Space) (hu : u ≠ 0) :
    0 < chartForm A B z u u := by
  apply hA _ (localPoint_unit B hp z)
  intro h
  exact hu (localPoint_fderiv_injective B hp z (h.trans (map_zero _).symm))

theorem chartForm_invertible (hp : unitSphereProduct p)
    (hA : ∀ y, unitSphereProduct y → Positive (A y)) (z : Space) :
    (chartForm A B z).IsInvertible := by
  have hi : Function.Injective (chartForm A B z) := by
    intro u v huv
    by_contra hne
    have pos := chartForm_positive B hp hA z (u - v) (sub_ne_zero.mpr hne)
    rw [map_sub (chartForm A B z), huv, sub_self] at pos
    exact lt_irrefl _ pos
  have dim : Module.finrank ℝ Space = Module.finrank ℝ Normal.Dual := by
    calc
      _ = Module.finrank ℝ (Space →ₗ[ℝ] ℝ) := Subspace.dual_finrank_eq.symm
      _ = _ := LinearMap.toContinuousLinearMap.finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq (chartForm A B z).toLinearMap hi dim
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem chartForm_symmetric (hp : unitSphereProduct p)
    (hA : ∀ y, unitSphereProduct y → Symmetric (A y)) (z : Space) :
    Normal.sym (chartForm A B z) :=
  fun u v ↦ hA _ (localPoint_unit B hp z)
    (fderiv ℝ (localPoint B) z u) (fderiv ℝ (localPoint B) z v)

theorem chartForm_smooth (hp : unitSphereProduct p)
    (hA : ∀ y, unitSphereProduct y → ContDiffAt ℝ ∞ A y) :
    ContDiff ℝ ∞ (chartForm A B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have h := (smooth_localPoint B).contDiffAt (x := z)
  have ha := (hA _ (localPoint_unit B hp z)).comp z h
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (localPoint B)) z := h.fderiv_right (by simp)
  apply smooth_operator
  apply smooth_operator
  exact (ha.fst'.fst'.clm_apply (hd.fst'.fst'.clm_apply contDiffAt_snd.fst')).clm_apply
    (hd.fst'.fst'.clm_apply contDiffAt_snd)

variable (C : TangentBasis q) {z : Space}

/-- On an overlap, differentiating the target chart after the transition
recovers the source chart differential. -/
theorem transition_fderiv (hp : unitSphereProduct p) (hq : unitSphereProduct q)
    (hz : chartPatch q (localPoint B z)) :
    (fderiv ℝ (localPoint C) ((localCoordinates C ∘ localPoint B) z)).comp
      (fderiv ℝ (localCoordinates C ∘ localPoint B) z) = fderiv ℝ (localPoint B) z := by
  have he : localPoint C ∘ (localCoordinates C ∘ localPoint B) =ᶠ[𝓝 z] localPoint B := by
    filter_upwards [(isOpen_transition_domain B q).mem_nhds hz] with y hy
    exact localPoint_localCoordinates C hq (localPoint_unit B hp y) hy
  rw [← fderiv_comp z ((smooth_localPoint C).differentiable (by simp) _)
    ((smooth_transition B C hz).differentiableAt (by simp))]
  exact he.fderiv_eq

theorem transition_fderiv_invertible (hp : unitSphereProduct p) (hq : unitSphereProduct q)
    (hz : chartPatch q (localPoint B z)) :
    (fderiv ℝ (localCoordinates C ∘ localPoint B) z).IsInvertible := by
  let T := fderiv ℝ (localCoordinates C ∘ localPoint B) z
  have hi : Function.Injective T := by
    intro u v huv
    apply localPoint_fderiv_injective B hp z
    rw [← transition_fderiv B C hp hq hz]
    exact congrArg (fderiv ℝ (localPoint C) _) huv
  let e := LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap hi rfl
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem chartForm_transition (A : E → Form) (hp : unitSphereProduct p)
    (hq : unitSphereProduct q) (hz : chartPatch q (localPoint B z)) (u v : Space) :
    chartForm A C ((localCoordinates C ∘ localPoint B) z)
      (fderiv ℝ (localCoordinates C ∘ localPoint B) z u)
      (fderiv ℝ (localCoordinates C ∘ localPoint B) z v) = chartForm A B z u v := by
  have hd := transition_fderiv B C hp hq hz
  have hv (w : Space) := congrArg (fun L : Space →L[ℝ] E ↦ L w) hd
  simp only [chartForm_apply, Function.comp_apply, ContinuousLinearMap.comp_apply] at hv ⊢
  rw [hv u, hv v, localPoint_localCoordinates C hq (localPoint_unit B hp z) hz]

end Hopf.Ambient.Cheeger.Parametric
