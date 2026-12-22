module

public import GlobalResolutions.BodyAnchor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi

@[expose] public section

/-!
# Section anchors for arbitrary families of degree-one generators

A free chart has finitely supported degree-one coefficients. Its dual
sections are arbitrary families. On an open finite-dimensional base the
images of the coordinates give a common finite support for all functions.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Smooth

variable {I J A : Type*} [CommRing A] [Algebra ℝ A]

/-- Contract a derivation into a free module with an arbitrary section
of its dual. The coefficients of the derivation supply the finite sum. -/
def freeSectionAnchor (Q : Derivation ℝ A (J →₀ A)) :
    (J → A) →ₗ[A] Derivation ℝ A A :=
  (Derivation.llcomp.flip Q).comp (Finsupp.bilinearCombination A A)

theorem freeSectionAnchor_sum (Q : Derivation ℝ A (J →₀ A)) (s : J → A) (f : A)
    {t : Finset J} (ht : (Q f).support ⊆ t) :
    freeSectionAnchor Q s f = ∑ j ∈ t, s j * Q f j := by
  change Finsupp.linearCombination A s (Q f) = _
  rw [Finsupp.linearCombination_apply_of_mem_supported A
    ((Finsupp.mem_supported A _).mpr (Finset.coe_subset.mpr ht))]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A component concentrated at one generator tests just that section entry. -/
theorem freeSectionAnchor_single (D : Derivation ℝ A A) (j : J) (s : J → A) :
    freeSectionAnchor ((Finsupp.lsingle j).compDer D) s = s j • D := by
  apply Derivation.ext
  intro f
  change Finsupp.linearCombination A s (Finsupp.single j (D f)) = s j * D f
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm]

variable [Fintype I] {U : Set (I → ℝ)}

theorem freeSectionAnchor_finite [Fintype J] (Q : Derivation ℝ (chart U) (J →₀ chart U)) :
    freeSectionAnchor Q = sectionAnchor (Finsupp.lcoeFun.compDer Q) := by
  apply LinearMap.ext
  intro s
  apply Derivation.ext
  intro f
  exact freeSectionAnchor_sum Q s f (Finset.subset_univ _)

open scoped Classical in
/-- All generators occurring in the images of the base coordinates. -/
def coordinateSupport (Q : Derivation ℝ (chart U) (J →₀ chart U)) : Finset J :=
  Finset.univ.biUnion fun i => (Q (coord U i)).support

variable [DecidableEq I]

theorem free_body_anchor (hU : IsOpen U) (Q : Derivation ℝ (chart U) (J →₀ chart U))
    (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (p : U) (j : J) :
    (Q (onChart f hf) j).1 p =
      ∑ i, (Q (coord U i) j).1 p * fderiv ℝ f p.1 (Pi.single i 1) :=
  body_anchor hU (Finsupp.lcoeFun.compDer Q) f hf p j

/-- One finite set works simultaneously for every element of the chart
algebra, independently of both the point and the section. -/
theorem support_subset_coordinates (hU : IsOpen U)
    (Q : Derivation ℝ (chart U) (J →₀ chart U)) (f : chart U) :
    (Q f).support ⊆ coordinateSupport Q := by
  classical
  obtain ⟨g, hg, he⟩ := f.property
  have e : f = onChart g hg := Subtype.ext (funext he).symm
  rw [e]
  intro j hj
  by_contra hn
  apply Finsupp.mem_support_iff.mp hj
  apply Subtype.ext
  funext p
  rw [free_body_anchor hU Q g hg p j]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hz : Q (coord U i) j = 0 :=
    Finsupp.notMem_support_iff.mp fun h => hn (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
  rw [hz]
  exact zero_mul _

/-- The coordinate expression for the anchor evaluated on any dual section. -/
theorem freeSectionAnchor_apply (hU : IsOpen U)
    (Q : Derivation ℝ (chart U) (J →₀ chart U)) (s : J → chart U)
    (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (p : U) :
    (freeSectionAnchor Q s (onChart f hf)).1 p =
      ∑ j ∈ coordinateSupport Q, (s j).1 p *
        ∑ i, (Q (coord U i) j).1 p * fderiv ℝ f p.1 (Pi.single i 1) := by
  rw [freeSectionAnchor_sum Q s _ (support_subset_coordinates hU Q _)]
  change (chart U).val (∑ j ∈ coordinateSupport Q, s j * Q (onChart f hf) j) p = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← free_body_anchor hU Q f hf p j]
  rfl

/-- The linear map on one fiber, in the base coordinates of the chart. -/
def fiberAnchor (Q : Derivation ℝ (chart U) (J →₀ chart U)) (p : U) :
    (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v := ∑ j ∈ coordinateSupport Q, v j • fun i => (Q (coord U i) j).1 p
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

/-- The action at a point depends only on the section value there.
The resulting tangent vector acts by the ordinary Fréchet derivative. -/
theorem freeSectionAnchor_eq_fderiv (hU : IsOpen U)
    (Q : Derivation ℝ (chart U) (J →₀ chart U)) (s : J → chart U)
    (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (p : U) :
    (freeSectionAnchor Q s (onChart f hf)).1 p =
      fderiv ℝ f p.1 (fiberAnchor Q p (fun j => (s j).1 p)) := by
  rw [freeSectionAnchor_apply hU]
  change _ = fderiv ℝ f p.1 (∑ j ∈ coordinateSupport Q,
    (s j).1 p • fun i => (Q (coord U i) j).1 p)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  let v := fun i => (Q (coord U i) j).1 p
  have expand : ∑ i, v i • (Pi.single i 1 : I → ℝ) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have e := congrArg (fderiv ℝ f p.1) expand
  simp only [map_sum, map_smul, smul_eq_mul] at e
  exact congrArg ((s j).1 p * ·) e

end GlobalResolutions.Smooth
