import Hopf.CheegerFirst
import Hopf.CheegerTransition
import Hopf.ProfileTheorem

/-!
# The zero locus and Hessian for ordinary sectional curvature
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction (Parameters Recovered sixSquares)
open Tube (hess)

attribute [local irreducible] familySection gForm

private theorem halve {F : Parameters → ℝ} {a : Parameters} {k : ℝ}
    (hs : ContDiffAt ℝ ∞ ((2 : ℝ) • F) a)
    (hd : fderiv ℝ ((2 : ℝ) • F) a = 0)
    (hh : ∀ w : Parameters, 2*k * sixSquares w ≤ hess ((2 : ℝ) • F) a w w ∧
      (hess ((2 : ℝ) • F) a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0)) :
    ContDiffAt ℝ ∞ F a ∧ fderiv ℝ F a = 0 ∧
    ∀ w : Parameters, k * sixSquares w ≤ hess F a w w ∧
      (hess F a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0) := by
  have hn : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨?_,?_,?_⟩
  · have h : ContDiffAt ℝ ∞ ((2 : ℝ)⁻¹ • ((2 : ℝ) • F)) a :=
      hs.const_smul (2 : ℝ)⁻¹
    rwa [inv_smul_smul₀ hn] at h
  · rw [fderiv_const_smul_field] at hd
    exact (smul_eq_zero.mp hd).resolve_left hn
  · intro w
    obtain ⟨lo,he⟩ := hh w
    have e : hess ((2 : ℝ) • F) a w = (2 : ℝ) • hess F a w := by
      simp only [hess,fderiv_const_smul_field]
      rfl
    rw [e] at lo he
    change 2*k * sixSquares w ≤ 2 * hess F a w w at lo
    rw [mul_assoc] at lo
    exact ⟨le_of_mul_le_mul_left lo (by norm_num),by simpa [smul_eq_zero,hn] using he⟩

/-- The estimate uses sectional curvature itself. The two longitude components
span the kernel. The constant may depend on time and is uniform over the torus. -/
def SixDirections (t : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ P : Plane, Equatorial P →
    ∃ (u v : ℝ) (f : Parameters → Plane) (l : Probe) (R : Columns → Parameters),
      let a : Parameters := ((u,v,0,0),0)
      let F := fun q ↦ familySection t 0 (f q)
      f a = P ∧ Recovered f a l R ∧ ContDiffAt ℝ ∞ F a ∧ fderiv ℝ F a = 0 ∧
        ∀ w : Parameters, k * sixSquares w ≤ hess F a w w ∧
          (hess F a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0)

/-- The pointwise, curve and local coordinate versions have one common time interval. -/
def FirstStage (t : ℝ) : Prop :=
  Admissible t 0 ∧ MetricOnProduct (gForm t 0) ∧
  (∀ p, unitSphereProduct p → aligned eC p → FlatGeodesic t p) ∧
  (∀ P, 0 ≤ familySection t 0 P ∧ (familySection t 0 P = 0 ↔ Equatorial P)) ∧
  (∀ (z : Frame ℝ) (L : Probe), Equatorial (plane z) → calibrates L z →
    EquatorHessian t L z) ∧ SixDirections t

theorem first_stage : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| < δ → FirstStage t := by
  obtain ⟨d,hd,h⟩ := plane_theoremII
  obtain ⟨b,hb,h'⟩ := Reduction.theoremII_reduced
  refine ⟨min d b,lt_min hd hb,?_⟩
  intro t h₀ ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have hn := abs_pos.mp h₀
  obtain ⟨ha,hg,hp,hH⟩ := h t h₁ hn
  obtain ⟨_,_,_,k,hk,hq⟩ := h' t h₂.le hn
  refine ⟨ha,rotation_metric ha,hg,hp,hH,k,hk,?_⟩
  intro P he
  obtain ⟨u,v,f,l,R,hf,hr,hs,hd',hh⟩ := hq P he
  exact ⟨u,v,f,l,R,hf,hr,halve (F := fun q ↦ familySection t 0 (f q)) hs hd' hh⟩

end Hopf.Ambient.Article
