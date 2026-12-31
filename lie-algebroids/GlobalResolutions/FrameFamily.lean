module

public import GlobalResolutions.FramePullback
public import GlobalResolutions.FrameTransition

@[expose] public section

/-!
# Graded families on one neighborhood
-/

open Set
open scoped Matrix.Norms.Operator ContDiff

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {k : ℕ} {G X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n d : Fin (k + 1) → G → ℕ} {T : Set X}
    {P : ∀ j g, X → Matrix (Fin (n j g)) (Fin (n j g)) ℝ}

/-- A common domain for the graded rectangular frames of a finite word. -/
structure GradedFrame (T : Set X)
    (P : ∀ j g, X → Matrix (Fin (n j g)) (Fin (n j g)) ℝ)
    (d : Fin (k + 1) → G → ℕ) where
  C : ∀ j g, X → Matrix (Fin (n j g)) (Fin (d j g)) ℝ
  D : ∀ j g, X → Matrix (Fin (d j g)) (Fin (n j g)) ℝ
  pieces : ∀ j g, FrameOn T (P j g) (C j g) (D j g)

namespace GradedFrame

def restrict (F : GradedFrame T P d) {T' : Set X} (h : T' ⊆ T) : GradedFrame T' P d :=
  ⟨F.C, F.D, fun j g => (F.pieces j g).mono h⟩

def pullback (F : GradedFrame T P d) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Set Y} {f : Y → X} (hf : ContDiff ℝ ∞ f) (hm : MapsTo f V T) :
    GradedFrame V (fun j g => P j g ∘ f) d :=
  ⟨fun j g => F.C j g ∘ f, fun j g => F.D j g ∘ f,
    fun j g => (F.pieces j g).comp hf hm⟩

/-- At a common point the two families have the same ranks in every degree. -/
theorem ranks {T' : Set X} {d' : Fin (k + 1) → G → ℕ}
    (F : GradedFrame T P d) (H : GradedFrame T' P d')
    {z : X} (hz : z ∈ T ∩ T') : d = d' := by
  funext j g
  have h := ((F.restrict inter_subset_left).pieces j g).transition_inverse
    ((H.restrict inter_subset_right).pieces j g) hz
  simp only [restrict] at h
  let e : (Fin (d' j g) → ℝ) ≃ₗ[ℝ] (Fin (d j g) → ℝ) :=
    LinearEquiv.ofLinearMap (F.D j g z * H.C j g z).mulVecLin (H.D j g z * F.C j g z).mulVecLin
      (by rw [← Matrix.mulVecLin_mul, h.1, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, h.2, Matrix.mulVecLin_one])
  simpa only [Module.finrank_pi, Fintype.card_fin] using e.symm.finrank_eq

end GradedFrame

/-- Choose the frames over entire simplices on a single parameter neighborhood. -/
theorem local_graded_frame [Finite G] {p : ℕ} {S : Set X} {x : X}
    {Q : ∀ j g, X × Times p → Matrix (Fin (n j g)) (Fin (n j g)) ℝ}
    (hq : ∀ j g, Extends (S ×ˢ ordered p) (Q j g))
    (hi : ∀ j g z, z ∈ S ×ˢ ordered p → Q j g z * Q j g z = Q j g z)
    (hx : x ∈ S) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ d, Nonempty (GradedFrame ((S ∩ U) ×ˢ ordered p) Q d) := by
  choose V ho hm d C D hf using fun j g => local_frame (hq j g) (hi j g) hx
  refine ⟨⋂ j, ⋂ g, V j g, isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite (ho j),
    mem_iInter.mpr fun j => mem_iInter.mpr (hm j), d, ⟨C, D, fun j g => (hf j g).mono ?_⟩⟩
  exact prod_mono_left (inter_subset_inter_right _
    ((iInter_subset _ j).trans (iInter_subset _ g)))

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
