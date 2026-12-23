import Hopf.ArticleShear
import Hopf.ArticleSpatial

/-!
# The Taylor expansion and both spatial estimates in the paper's units
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

/-- Twice the curvature on the sheared plane in equation (6.3). -/
def sharpValue (t : ℝ) (P : Plane) (r : ℝ) := 2 * familySection t r (planeShear r P)

def firstTerm (t : ℝ) (P : Plane) : ℝ := deriv (sharpValue t P) 0

def secondTerm (t : ℝ) (P : Plane) : ℝ := deriv (deriv (sharpValue t P)) 0 / 2

attribute [local irreducible] familySection planeShear curve sec

theorem sharp_curve (t : ℝ) (x : Frame ℝ) {r : ℝ} (hr : |r| < 1) :
    curve t x r = 9 * sharpValue t (plane x) r := by
  rw [sharpValue,planeShear_frame hr,family_section,curve_eq t x hr]
  ring

theorem sharp_terms (t : ℝ) (x : Frame ℝ) :
    firstCoeff t x = 9 * firstTerm t (plane x) ∧
    secondCoeff t x = 9 * secondTerm t (plane x) := by
  have he : curve t x =ᶠ[𝓝 0] (9 : ℝ) • sharpValue t (plane x) :=
    Metric.eventually_nhds_iff.mpr ⟨1,one_pos,fun r hr ↦
      sharp_curve t x (by simpa [Real.dist_eq] using hr)⟩
  have hd : deriv ((9 : ℝ) • sharpValue t (plane x)) = (9 : ℝ) • deriv (sharpValue t (plane x)) :=
    funext fun _ ↦ deriv_const_smul_field _ _
  unfold firstCoeff secondCoeff firstTerm secondTerm
  rw [he.deriv_eq,he.deriv.deriv_eq,hd,deriv_const_smul_field]
  simp only [Pi.smul_apply,smul_eq_mul]
  exact ⟨trivial,by ring⟩

/-- Equation (6.4), on all planes with one remainder constant. -/
theorem sharp_expansion :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ t r : ℝ, |t| < ε → |r| < ε → ∀ P,
      |sharpValue t P r - (2*familySection t 0 P + r*firstTerm t P + r^2*secondTerm t P)| ≤
        A*|r|^3 := by
  obtain ⟨M,δ,hM,hδ,h⟩ := curvature_taylor
  refine ⟨M/9,min δ 1,by positivity,lt_min hδ one_pos,?_⟩
  intro t r ht hr P
  obtain ⟨x,rfl⟩ := plane_surjective P
  obtain ⟨hl,hi⟩ := sharp_terms t x
  have he := (h t r (lt_min_iff.mp ht).1 (lt_min_iff.mp hr).1 x).2
  rw [sharp_curve t x (lt_min_iff.mp hr).2,hl,hi,abs_le] at he
  rw [family_section,abs_le]
  constructor <;> linarith only [he]

/-- Equation (6.6) on a single disk for every anchor near a marked axis. -/
theorem recentered_bounds {b r δ C : ℝ} {hb : Reduction.Window directions b}
    {s : Reduction.Motion} (law : ProfileLaw hb r δ C s) :
    ∃ A ε ρ : ℝ, 0 < A ∧ 0 < ε ∧ 0 < ρ ∧ ρ ≤ r ∧
      ∀ t : ℝ, 0 < t → t < ε → ∀ z : Axes, tilt z < ρ → ∀ v : Four, ‖v‖ < ρ →
        let P := project hb (z,v)
        let w := ‖v-s z t‖
        let d := tilt z
        |firstTerm t P| ≤ A*(t^2*w + t^4*d + w^2 + d^2) ∧
        |secondTerm t P - (16/9)*t^3| ≤ A*(t^4 + w + d) := by
  obtain ⟨A,ε,ρ,hA,hε,hρ,hr,h⟩ := spatial_coefficients law
  refine ⟨A/9,ε,ρ,by positivity,hε,hρ,hr,?_⟩
  intro t ht he z hz v hv
  obtain ⟨hl,hi⟩ := sharp_terms t (normalFrame hb (z,v))
  obtain ⟨h₁,h₂⟩ := h t ht he z hz v hv
  dsimp only [project]
  rw [hl,abs_le] at h₁
  rw [hi,abs_le] at h₂
  rw [abs_le,abs_le]
  exact ⟨by constructor <;> linarith only [h₁],by constructor <;> linarith only [h₂]⟩

end Hopf.Ambient.Article
