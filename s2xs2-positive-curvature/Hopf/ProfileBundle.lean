import Hopf.ProfilePullback

/-!
# Taylor data for a bundle of normal parametrizations
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

variable {Z B M : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup M] [NormedSpace ℝ M]
  {N : Z → Type} [∀ z, NormedAddCommGroup (N z)] [∀ z, NormedSpace ℝ (N z)]
  {a : Z → ↥anchors} {φ : ∀ z, N z → Columns}

/-- A family of transverse parametrizations over oriented anchors. -/
def pulled {Z : Type} {N : Z → Type} (a : Z → ↥anchors) (φ : ∀ z, N z → Columns) :
    Tube.Family N :=
  fun z t v ↦ twice t (shifted (a z).val (φ z v))

def pullScalar {Z : Type} {N : Z → Type} (a : Z → ↥anchors) (φ : ∀ z, N z → Columns)
    (f : Columns → ℝ) : Tube.Scalar N :=
  fun z v ↦ f (shifted (a z).val (φ z v))

variable {A : TubeData B M N (pulled a φ)}

/-- The bundle chart data specify the domain, regularity and initial normal minimum.
Every displaced triple on the time-zero domain must represent an actual tangent plane. -/
structure Presentation (A : TubeData B M N (pulled a φ)) : Prop where
  vertical : ∀ z, Vertical (a z).property (φ z)
  frames : ∀ z v, (0,v) ∈ A.domain z →
    ∃ x : Frame ℝ, shifted (a z).val (φ z v) = columns x

theorem Presentation.taylor (h : Presentation A) :
    TaylorData A (pullScalar a φ secondValue) (pullScalar a φ thirdValue)
      (pullScalar a φ fourthValue) := by
  refine ⟨?_, fun z ↦ (h.vertical z).vanishing.1, fun z ↦ (h.vertical z).vanishing.2.1⟩
  intro z v hv
  obtain ⟨x,hx⟩ := h.frames z v hv
  simp only [pulled, pullScalar, hx]
  exact time_expansion x

theorem Presentation.profile [FiniteDimensional ℝ M] (h : Presentation A) (z : Z) :
    fourth (pulled a φ) (pullScalar a φ secondValue) (pullScalar a φ fourthValue) z =
      normalProfile (a z).val := by
  obtain ⟨c,_,_⟩ := A.cover z
  let : FiniteDimensional ℝ (N z) :=
    FiniteDimensional.of_injective (c.frame z).symm.toLinearEquiv.toLinearMap
      (c.frame z).symm.injective
  exact (h.vertical z).fourth

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ B] [CompactSpace Z]

/-- The expansion of Proposition 3.1 in any such tube. Its derivative version
holds on each compact base chart with the same time window. -/
theorem Presentation.expansion (h : Presentation A) :
    ∃ r d s, Minimizer A r d s ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
        |reduced (pulled a φ) s z t - t^4 * normalProfile (a z).val| ≤ C * |t|^5) ∧
      ∀ c ∈ A.charts, ∀ K : Set B, IsCompact K → K ⊆ c.base.target →
        BaseEstimate (errorTerm (c.minimum (pulled a φ) s) 4
          (fun y ↦ normalProfile (a (c.base.symm y)).val)) 5 K (d/2) := by
  obtain ⟨r,d,s,hs,_,he⟩ := lemma22 A
  obtain ⟨⟨C,hC,hb⟩,hc⟩ := he _ _ _ h.taylor
  refine ⟨r,d,s,hs,⟨C,hC,fun z t ht ↦ ?_⟩,?_⟩
  · rw [← h.profile]
    exact (hb z t ht).2.2
  intro c hi K hK hsub
  simpa only [Function.comp_def, h.profile] using (hc c hi K hK hsub).1.remainder

end Hopf.Ambient.Reduction
