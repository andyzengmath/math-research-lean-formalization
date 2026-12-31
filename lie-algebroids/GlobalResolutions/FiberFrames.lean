module

public import GlobalResolutions.FiberCoordinates
public import GlobalResolutions.FrameCoordinates
public import GlobalResolutions.FrameImage
public import GlobalResolutions.SmoothFormCoordinates

@[expose] public section

/-!
# Smoothness in rectangular frames

The rows of a smooth frame read off local coordinates of a column in the
projected subspace. The frame columns recover the original vector. Both
operations preserve joint smoothness of relative alternating forms.
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.ProjectiveFrame
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {p k n d : ℕ}

/-- The columns are the values of a jointly smooth field of alternating maps. -/
def SmoothColumns (b : P → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ) : Prop :=
  ∃ H : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ),
    Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧ ∀ x t v, b x t v = H x t v

theorem smoothColumns_iff_entries (b : P → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ) :
    SmoothColumns b ↔ ∀ j, ∃ F : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v j := by
  rw [joint_alternating_pi_iff (fun j x t v => b x t v j)]
  constructor
  · rintro ⟨H, hH, he⟩
    exact ⟨H, hH, fun x t v j => congrFun (he x t v).symm j⟩
  · rintro ⟨H, hH, he⟩
    exact ⟨H, hH, fun x t v => (funext (he x t v)).symm⟩

private theorem joint_sum_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Fin n → ↥P → ↥(ordered p) → ℝ} {u : Fin n → ↥P → ↥(ordered p) → V}
    (ha : ∀ i, Joint 𝓘(ℝ, ℝ) (a i)) (hu : ∀ i, Joint 𝓘(ℝ, V) (u i)) :
    Joint 𝓘(ℝ, V) (fun x t => ∑ i, a i x t • u i x t) := by
  intro x t
  obtain ⟨W, f, ho, hm, hf, he⟩ := (joint_pi_iff (fun x t i => a i x t)).mpr ha x t
  obtain ⟨Z, g, hZ, hz, hg, he'⟩ := (joint_pi_iff (fun x t i => u i x t)).mpr hu x t
  refine ⟨W ∩ Z, fun z => ∑ i, f z i • g z i, ho.inter hZ, ⟨hm, hz⟩, ?_, ?_⟩
  · apply contMDiffOn_iff_contDiffOn.mpr
    apply ContDiffOn.sum
    intro i _
    exact ((contDiffOn_pi.mp (contMDiffOn_iff_contDiffOn.mp hf) i).mono inter_subset_left).smul
      ((contDiffOn_pi.mp (contMDiffOn_iff_contDiffOn.mp hg) i).mono inter_subset_right)
  · intro y s hys
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·)
      (congrFun (he y s hys.1) i) (congrFun (he' y s hys.2) i)

variable {b : P → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ}

/-- A rectangular matrix of jointly smooth scalar fields acts on smooth columns. -/
theorem SmoothColumns.mulVec {D : P → ↥(ordered p) → Matrix (Fin d) (Fin n) ℝ}
    (hb : SmoothColumns b) (hD : ∀ j i, Joint 𝓘(ℝ, ℝ) (fun x t => D x t j i)) :
    SmoothColumns (fun x t v => (D x t).mulVec (b x t v)) := by
  choose F hF he using (smoothColumns_iff_entries b).mp hb
  refine (smoothColumns_iff_entries _).mpr fun j => ?_
  refine ⟨fun x t => ∑ i, D x t j i • F i x t, joint_sum_smul (hD j) hF, ?_⟩
  intro x t v
  simp only [sum_apply, smul_apply, smul_eq_mul, he, Matrix.mulVec, dotProduct]

private theorem joint_entry {D : E × Times p → Matrix (Fin d) (Fin n) ℝ}
    (hD : Extends (P ×ˢ ordered p) D) (j : Fin d) (i : Fin n) :
    Joint 𝓘(ℝ, ℝ) (fun (x : P) (t : ordered p) => D (x.val, t.val) j i) := by
  intro x t
  obtain ⟨W, g, ho, hs, hg, he⟩ := hD.entry j i
  exact ⟨W, g, ho, hs ⟨x.property, t.property⟩, contMDiffOn_iff_contDiffOn.mpr hg,
    fun y s _ => he ⟨y.property, s.property⟩⟩

theorem joint_mulVec {D : E × Times p → Matrix (Fin d) (Fin n) ℝ}
    (hD : Extends (P ×ˢ ordered p) D)
    {u : P → ↥(ordered p) → Fin n → ℝ} (hu : ∀ i, Joint 𝓘(ℝ, ℝ) (fun x t => u x t i)) :
    Joint 𝓘(ℝ, Fin d → ℝ) (fun x t => (D (x.val, t.val)).mulVec (u x t)) := by
  refine (joint_pi_iff _).mpr fun j => ?_
  exact joint_sum_smul (joint_entry hD j) hu

theorem SmoothColumns.mulVec_of_extends {D : E × Times p → Matrix (Fin d) (Fin n) ℝ}
    (hb : SmoothColumns b) (hD : Extends (P ×ˢ ordered p) D) :
    SmoothColumns (fun x t v => (D (x.val, t.val)).mulVec (b x t v)) := by
  exact hb.mulVec (D := fun x t => D (x.val, t.val)) (joint_entry hD)

variable {Q : E × Times p → Matrix (Fin n) (Fin n) ℝ}
    {C : E × Times p → Matrix (Fin n) (Fin d) ℝ}
    {D : E × Times p → Matrix (Fin d) (Fin n) ℝ}

/-- Smoothness in the ambient columns agrees with smoothness in the frame. -/
theorem smoothColumns_iff_frame (hf : FrameOn (P ×ˢ ordered p) Q C D)
    (hQ : ∀ (x : P) (t : ordered p) v, (Q (x.val, t.val)).mulVec (b x t v) = b x t v) :
    SmoothColumns b ↔ SmoothColumns (fun x t v => (D (x.val, t.val)).mulVec (b x t v)) := by
  refine ⟨fun hb => hb.mulVec_of_extends hf.2.1, fun hb => ?_⟩
  have he : (fun (x : P) (t : ordered p) v =>
      (C (x.val, t.val)).mulVec ((D (x.val, t.val)).mulVec (b x t v))) = b := by
    funext x t v
    rw [Matrix.mulVec_mulVec, (hf.2.2 _ ⟨x.property, t.property⟩).1, hQ]
  rw [← he]
  exact hb.mulVec_of_extends hf.1

variable {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    {i : G →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] G}

/-- The section formula for frame coordinates determines the coordinates of every value. -/
theorem frame_apply {X T U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {χ : X → T → A →+* ℝ} (b : FiberForm χ G U k) (x : X) (t : T)
    {B : Matrix (Fin d) (Fin n) ℝ} {e : Fiber (χ x t) G ≃ₗ[ℝ] (Fin d → ℝ)}
    (he : ∀ g, e (Fiber.sectionValue (χ x t) g) = B.mulVec (χ x t ∘ i g)) (v : Fin k → U) :
    e (b x t v) = B.mulVec (coordinates i b x t v) := by
  let L : Fiber (χ x t) G →ₗ[ℝ] Fin n → ℝ :=
    LinearMap.pi fun j => Fiber.test (χ x t) ((LinearMap.proj j).comp i)
  have hL (g : G) : L (Fiber.sectionValue (χ x t) g) = χ x t ∘ i g :=
    funext fun j => Fiber.test_sectionValue (χ x t) ((LinearMap.proj j).comp i) g
  funext j
  let π : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hp : π.comp e.toLinearMap = π.comp (B.mulVecLin.comp L) := by
    apply Fiber.covector_ext
    intro g
    exact congrArg π ((he g).trans (congrArg B.mulVec (hL g).symm))
  exact LinearMap.congr_fun hp (b x t v)

variable {χ : P → ↥(ordered p) → A →+* ℝ}

theorem exists_frameEquiv (hi : r.comp i = LinearMap.id) (hf : FrameOn (P ×ˢ ordered p) Q C D)
    (hQ : ∀ (x : P) (t : ordered p), Q (x.val, t.val) = (χ x t).mapMatrix (projection i r)) :
    ∃ e : ∀ x t, Fiber (χ x t) G ≃ₗ[ℝ] (Fin d → ℝ),
      ∀ x t g, e x t (Fiber.sectionValue (χ x t) g) = (D (x.val, t.val)).mulVec (χ x t ∘ i g) := by
  have h (x : P) (t : ordered p) :
      ∃ e : Fiber (χ x t) G ≃ₗ[ℝ] (Fin d → ℝ),
        ∀ g, e (Fiber.sectionValue (χ x t) g) = (D (x.val, t.val)).mulVec (χ x t ∘ i g) := by
    let : Algebra A ℝ := (χ x t).toAlgebra
    have hp := hf.2.2 (x.val, t.val) ⟨x.property, t.property⟩
    exact fiber_coordinates hi (hp.1.trans (hQ x t)) hp.2
  choose e he using h
  exact ⟨e, he⟩

theorem smoothColumns_iff_frameEquiv (hi : r.comp i = LinearMap.id)
    (hf : FrameOn (P ×ˢ ordered p) Q C D)
    (hQ : ∀ (x : P) (t : ordered p), Q (x.val, t.val) = (χ x t).mapMatrix (projection i r))
    (e : ∀ x t, Fiber (χ x t) G ≃ₗ[ℝ] (Fin d → ℝ))
    (he : ∀ x t g, e x t (Fiber.sectionValue (χ x t) g) =
      (D (x.val, t.val)).mulVec (χ x t ∘ i g)) (b : FiberForm χ G (Times p) k) :
    SmoothColumns (coordinates i b) ↔ SmoothColumns (fun x t v => e x t (b x t v)) := by
  have eq : (fun x t v => e x t (b x t v)) =
      (fun x t v => (D (x.val, t.val)).mulVec (coordinates i b x t v)) :=
    funext fun x => funext fun t => funext (frame_apply b x t (he x t))
  rw [eq]
  apply smoothColumns_iff_frame hf
  intro x t v
  rw [hQ]
  exact coordinates_fixed hi b x t v

end GlobalResolutions.Kernel.CE.FiberForm
