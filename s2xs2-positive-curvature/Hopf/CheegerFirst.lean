import Hopf.CheegerEquator
import Hopf.CheegerFamily

/-!
# The first deformation on the tangent plane bundle
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

attribute [local irreducible] sec familySection heights heightSq planeRate normalForm

variable {L : Probe} {z : Frame ℝ}

theorem equator_rates (h : calibrates L z) (hz : heightSq (columns z) = 0) (w : Columns) :
    w ∈ sliceKernel L (equatorSpace z) ↔
      ∃ x : ℝ → Plane, PlaneCurve x ∧ x 0 = plane z ∧ planeRate L x = w ∧
        ∀ s, Equatorial (x s) := by
  constructor
  · rintro ⟨he,hr⟩
    obtain ⟨x,hx,rfl,rfl,hf⟩ := (equatorSpace_iff hz _).mp he
    obtain ⟨y,hy,h₀,hv,hc⟩ := normalize_curve hx h hr
    refine ⟨_, plane_curve_of_frame hy, congrArg plane h₀,
      (rate_of_frame (fun s ↦ (hc s).1)).trans hv, fun s ↦ ?_⟩
    rcases (hc s).2 with e | e
    · rw [e, equatorial_iff]
      exact hz
    · rw [plane_eq_iff.mpr e, equatorial_iff]
      exact hf s
  · rintro ⟨x,hx,he,rfl,hf⟩
    obtain ⟨y,hy,hp,he',hv⟩ := lift_through h hx he
    have ha (s : ℝ) := (equatorial_iff (y s)).mp (by rw [hp]; exact hf s)
    exact ⟨(equatorSpace_iff hz _).mpr ⟨y,hy,he',hv,ha⟩,
      planeRate_rows hx (he.symm ▸ center_domain h)⟩

theorem height_rates (h : calibrates L z) (hz : heightSq (columns z) = 0) (v : E) :
    ∃ x : ℝ → Plane, PlaneCurve x ∧ x 0 = plane z ∧ heights (planeRate L x) = v := by
  let a := rows L (liftHeights v)
  let w := liftHeights v - basisRate z a
  have hw : w ∈ frameSpace z := (frameSpace z).sub_mem (lift_in_frame hz v) (basisRate_mem z a)
  have hr : rows L w = 0 := by
    unfold w
    rw [map_sub, rows_basis h, sub_self]
  obtain ⟨x,hx,e,d⟩ := (plane_velocities h w).mp ⟨hw,hr⟩
  refine ⟨x,hx,e,?_⟩
  rw [d, show w = liftHeights v - basisRate z a from rfl, map_sub, heights_basisRate hz,
    heights_lift, sub_zero]

/-- A normal coordinate model at the equatorial zero plane of the first deformation. -/
def EquatorHessian (t : ℝ) (L : Probe) (z : Frame ℝ) : Prop :=
  Symmetric (normalForm t z) ∧ Positive (normalForm t z) ∧
  Module.finrank ℝ (sliceKernel L (equatorSpace z)) = 2 ∧
  (∀ v : E, ∃ x : ℝ → Plane,
    PlaneCurve x ∧ x 0 = plane z ∧ heights (planeRate L x) = v) ∧
  ∀ x : ℝ → Plane, PlaneCurve x → x 0 = plane z →
    let f := familySection t 0 ∘ x
    let w := planeRate L x
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = normalForm t z (heights w) (heights w) ∧
    (0 < deriv (deriv f) 0 ↔ ¬∃ y : ℝ → Plane, PlaneCurve y ∧ y 0 = x 0 ∧
      planeRate L y = w ∧ ∀ s, Equatorial (y s))

theorem equator_hessian {t : ℝ} (ht : Admissible t 0) (hn : ∀ z : Frame ℝ, 0 ≤ sec t 0 z)
    (h : calibrates L z) (hz : heightSq (columns z) = 0) (hh : NormalHessian t z) :
    EquatorHessian t L z := by
  refine ⟨hh.1, hh.2.1, equator_slice_dimension h hz, height_rates h hz, ?_⟩
  intro x hx he
  have hr := planeRate_rows hx (he.symm ▸ center_domain h)
  obtain ⟨y,hy,hp,rfl,hv⟩ := lift_through h hx he
  have eq : familySection t 0 ∘ x = fun s ↦ sec t 0 (y s) := by
    funext s
    rw [Function.comp_apply, ← hp s, family_section]
  dsimp only
  rw [eq, he, ← equator_rates h hz, ← hv]
  have e : frameSpeed y ∈ sliceKernel L (equatorSpace (y 0)) ↔
      equatorVelocity (y 0) (frameSpeed y) := by
    rw [hv]
    exact (and_iff_left hr).trans (equatorSpace_iff hz _)
  exact ⟨(second_normal ht hn hy hz).1, (second_normal ht hn hy hz).2,
    (normal_second_positive ht hn hy hz hh).trans (not_congr e.symm)⟩

theorem plane_theoremII :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ≠ 0 →
      Admissible t 0 ∧
      (∀ p : E, unitSphereProduct p → aligned eC p → FlatGeodesic t p) ∧
      (∀ P, 0 ≤ familySection t 0 P ∧ (familySection t 0 P = 0 ↔ Equatorial P)) ∧
      ∀ (z : Frame ℝ) (L : Probe), Equatorial (plane z) → calibrates L z →
        EquatorHessian t L z := by
  obtain ⟨δ,hd,h⟩ := theoremII
  refine ⟨δ,hd,?_⟩
  intro t ht ne
  obtain ⟨ha,hg,hz,_⟩ := h t ht ne
  refine ⟨ha,hg,?_,?_⟩
  · intro P
    obtain ⟨x,rfl⟩ := plane_surjective P
    rw [family_section, equatorial_iff]
    exact ⟨(hz x).1, (hz x).2.1⟩
  · intro z L he hl
    have e := (equatorial_iff z).mp he
    exact equator_hessian ha (fun x ↦ (hz x).1) hl e ((hz z).2.2 e).1

end Hopf.Ambient.Cheeger.Parametric
