import Hopf.CheegerPlaneRate
import Hopf.TheoremI
import Hopf.TheoremII

/-!
# The rotation family on the unoriented plane bundle

Sectional curvature descends from ordered tangent generators to
the subspace, is jointly smooth in each normalized chart and attains the same
sharp minimum.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

attribute [local irreducible] sec sectionValue representative

def familySection (t r : ℝ) (P : Plane) : ℝ := sec t r (representative P)

attribute [local irreducible] familySection

theorem family_section (t r : ℝ) (x : Frame ℝ) :
    familySection t r (plane x) = sec t r x := by
  obtain ⟨hp,a,b,c,d,hd,hu,hv⟩ := plane_eq_iff.mp (plane_rep (plane x))
  rw [familySection, sec, sec]
  rw [hp, hu, hv, sectionValue_basis t r x.hp _ _ _ _ _ _ hd]

theorem family_coordinates (t r : ℝ) {L : Probe} {P : Plane} (h : P ∈ domain L) :
    let q := coordinates L P
    familySection t r P = sectionValue t r q.1 q.2.1 q.2.2 := by
  obtain ⟨x,rfl,hx,_⟩ := coordinates_spec h
  rw [coordinates_center hx, family_section, sec]
  rfl

theorem family_smooth {t r : ℝ} (ha : Admissible t r) {L : Probe} {q : Columns}
    (h : q ∈ slice L) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Columns ↦
      sectionValue z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (t,r,q) :=
  smooth_sectionValue contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
    contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd ha
    (inSlice h).hp (inSlice h).independent

theorem family_continuous {t r : ℝ} (ha : Admissible t r) : Continuous (familySection t r) := by
  apply plane_quotient.continuous_iff.mpr
  have e : familySection t r ∘ plane = sec t r := funext (family_section t r)
  rw [e, continuous_iff_continuousAt]
  intro x
  let f (q : Columns) := sectionValue t r q.1 q.2.1 q.2.2
  have h : ContDiffAt ℝ ∞ f (columns x) := smooth_sectionValue contDiffAt_const contDiffAt_const
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd ha x.hp x.independent
  unfold sec
  exact h.continuousAt.comp columns_continuous.continuousAt

theorem minimum_planes {t r : ℝ} {x : Frame ℝ} (hx : ∀ y, sec t r x ≤ sec t r y) :
    ∀ P, familySection t r (plane x) ≤ familySection t r P := by
  intro P
  rw [family_section]
  rw [familySection]
  exact hx (representative P)

/-- Theorem I, with one signed window and a minimum over actual tangent subspaces. -/
theorem plane_theoremI :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
        Admissible t r ∧ (∀ P, 0 < familySection t r P) ∧
        ∃ P, (∀ Q, familySection t r P ≤ familySection t r Q) ∧
          (8/9 - k*t)*r^2*t^3 ≤ familySection t r P ∧
          familySection t r P ≤ (8/9)*r^2*t^3 := by
  obtain ⟨ε,c,k,he,hc,hk,h⟩ := sharp_minimum
  refine ⟨ε,c,k,he,hc,hk,?_⟩
  intro t r ht ht' hr hr'
  obtain ⟨ha, hp, x, hm, hl, hu⟩ := h t r ht ht' hr hr'
  refine ⟨ha,fun P ↦ by rw [familySection]; exact hp _, plane x,
    minimum_planes (x := x) (t := t) (r := r) hm, ?_⟩
  rw [family_section]
  exact ⟨hl,hu⟩

theorem plane_examples :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ t : ℝ, 0 < t → t < δ →
      (Admissible t (t^15) ∧ (∀ P, 0 < familySection t (t^15) P) ∧
        ∃ P, (∀ Q, familySection t (t^15) P ≤ familySection t (t^15) Q) ∧
          |familySection t (t^15) P - (8/9)*t^33| ≤ k*t^34) ∧
      (Admissible t (t^5) ∧ (∀ P, 0 < familySection t (t^5) P) ∧
        ∃ P, (∀ Q, familySection t (t^5) P ≤ familySection t (t^5) Q) ∧
          |familySection t (t^5) P - (8/9)*t^13| ≤ k*t^14) := by
  obtain ⟨δ,k,hd,hk,h⟩ := power_examples
  refine ⟨δ,k,hd,hk,?_⟩
  intro t ht he
  obtain ⟨⟨a,b,x,m,e⟩,⟨a',b',x',m',e'⟩⟩ := h t ht he
  exact ⟨⟨a, fun P ↦ by rw [familySection]; exact b _, plane x, minimum_planes m,
      by simpa only [family_section] using e⟩,
    ⟨a', fun P ↦ by rw [familySection]; exact b' _, plane x', minimum_planes m',
      by simpa only [family_section] using e'⟩⟩

end Hopf.Ambient.Cheeger.Parametric
