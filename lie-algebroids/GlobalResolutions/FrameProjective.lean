module

public import GlobalResolutions.FrameCoordinates
public import GlobalResolutions.FrameLocal
public import Mathlib.RingTheory.Finiteness.Projective

@[expose] public section

/-!
# Smooth local coordinates on finite projective modules

The evaluations may be any ring maps into the reals that are smooth
on each scalar. They define the fiber algebra separately at each point.
-/

open Set
open scoped Matrix.Norms.Operator TensorProduct

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E A M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommRing A]
    [AddCommGroup M] [Module A M] {S T : Set E} {χ : E → A →+* ℝ}

/-- A frame for an evaluated finite free presentation, with its meaning on
each real tensor fiber and smooth coordinate functions for every section. -/
def CoordinatesOn (M : Type*) [AddCommGroup M] [Module A M] (S : Set E)
    (χ : E → A →+* ℝ) : Prop :=
  ∃ (n d : ℕ) (i : M →ₗ[A] Fin n → A) (r : (Fin n → A) →ₗ[A] M)
      (C : E → Matrix (Fin n) (Fin d) ℝ) (D : E → Matrix (Fin d) (Fin n) ℝ),
    r.comp i = LinearMap.id ∧
    FrameOn S (fun z => (χ z).mapMatrix (projection i r)) C D ∧
    (∀ z ∈ S, letI := (χ z).toAlgebra
      ∃ e : (ℝ ⊗[A] M) ≃ₗ[ℝ] (Fin d → ℝ),
        ∀ v, e (1 ⊗ₜ[A] v) = (D z).mulVec (χ z ∘ i v)) ∧
    ∀ v j, Extends S (fun z => (D z).mulVec (χ z ∘ i v) j)

theorem CoordinatesOn.mono (h : CoordinatesOn M S χ) (ht : T ⊆ S) : CoordinatesOn M T χ := by
  obtain ⟨n, d, i, r, C, D, hi, hf, he, hs⟩ := h
  exact ⟨n, d, i, r, C, D, hi, hf.mono ht, fun z hz => he z (ht hz),
    fun v j => (hs v j).mono ht⟩

/-- A specified splitting works on every parameter neighborhood. -/
theorem coordinates_of_frame {n d : ℕ} {i : M →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] M}
    {C : E → Matrix (Fin n) (Fin d) ℝ} {D : E → Matrix (Fin d) (Fin n) ℝ}
    (hi : r.comp i = LinearMap.id) (hs : ∀ a, Extends S (fun z => χ z a))
    (hf : FrameOn S (fun z => (χ z).mapMatrix (projection i r)) C D) :
    CoordinatesOn M S χ := by
  refine ⟨n, d, i, r, C, D, hi, hf, ?_, ?_⟩
  · intro z hz
    let : Algebra A ℝ := (χ z).toAlgebra
    exact fiber_coordinates hi (hf.2.2 z hz).1 (hf.2.2 z hz).2
  · intro v j
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    exact extends_sum Finset.univ (fun k z => D z j k * χ z (i v k))
      fun k _ => (hf.2.1.entry j k).mul (hs (i v k))

variable {p : ℕ} {ev : E × Times p → A →+* ℝ} {x : E}

/-- Obtain frames using the same splitting at every parameter. -/
theorem local_frame_of_split {n : ℕ} {i : M →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] M}
    (hi : r.comp i = LinearMap.id)
    (hs : ∀ a, Extends (S ×ˢ ordered p) (fun z => ev z a)) (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ (d : ℕ) (C : E × Times p → Matrix (Fin n) (Fin d) ℝ)
        (D : E × Times p → Matrix (Fin d) (Fin n) ℝ),
        FrameOn ((S ∩ U) ×ˢ ordered p) (fun z => (ev z).mapMatrix (projection i r)) C D := by
  refine local_frame (P := fun z => (ev z).mapMatrix (projection i r))
    (extends_matrix fun j k => hs (projection i r j k)) ?_ hx
  intro z _
  rw [← map_mul, projection_mul hi]

theorem local_coordinates (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M]
    (hs : ∀ a, Extends (S ×ˢ ordered p) (fun z => ev z a)) (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ CoordinatesOn M ((S ∩ U) ×ˢ ordered p) ev := by
  obtain ⟨n, r, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  obtain ⟨U, ho, hm, d, C, D, hf⟩ := local_frame_of_split hi hs hx
  exact ⟨U, ho, hm, coordinates_of_frame hi
    (fun a => (hs a).mono (prod_mono_left inter_subset_left)) hf⟩

/-- One parameter neighborhood suffices for a finite family, for example
the degrees of a finite list of bounded graded coefficients. -/
theorem local_coordinates_family {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ j, Module.Finite A (M j)] [∀ j, Module.Projective A (M j)]
    (hs : ∀ a, Extends (S ×ˢ ordered p) (fun z => ev z a)) (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ j, CoordinatesOn (M j) ((S ∩ U) ×ˢ ordered p) ev := by
  choose U ho hm h using fun j => local_coordinates (M j) hs hx
  refine ⟨⋂ j, U j, isOpen_iInter_of_finite ho, mem_iInter.mpr hm, fun j =>
    (h j).mono (prod_mono_left (inter_subset_inter_right _ ?_))⟩
  exact iInter_subset U j

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
