module

public import GlobalResolutions.TwistTaylor
public import GlobalResolutions.TwistVertices

@[expose] public section

/-!
# Reparameterization of the framed Taylor series

Only the external parameter varies. The integration domains and ordered
slots are fixed, so the equalities hold for arbitrary parameter maps.
Local ambient smooth extensions then give the coefficient hypothesis
for the pulled-back family, including on parameter sets with corners.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {I E F A : Type*} {d k : ℕ}

section Pullback

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Precompose the parameter coordinate in every form component. -/
def reparam (f : Components I E A d) (g : F → E) : Components I F A d :=
  fun i a z => f i a (g z.1, z.2)

theorem vertexTerm_reparam (m : Fin k → ℤ) (v : Input k → E → A) (g : F → E)
    (j : Fin (k + 1) → ℕ) (y : F) :
    vertexTerm m (fun i => v i ∘ g) j y = vertexTerm m v j (g y) := rfl

theorem vertexSum_reparam (m : Fin k → ℤ) (v : Input k → E → A) (g : F → E) (y : F) :
    (∑' j, vertexTerm m (fun i => v i ∘ g) j y) = ∑' j, vertexTerm m v j (g y) :=
  tsum_congr fun j => vertexTerm_reparam m v g j y

end Pullback

variable [NormedRing A] [NormedAlgebra ℝ A]

/-- The entire homogeneous expansion, including zero slots, evaluates at
the original parameter point. -/
theorem blockTerm_reparam (m : Fin k → ℤ) (f : Components (Input k) E A d) (g : F → E)
    (j : Fin (k + 1) → ℕ) (y : F) :
    blockTerm m (reparam f g) j y = blockTerm m f j (g y) := rfl

/-- Reparameterization commutes with all Taylor components and the object series. -/
theorem taylor_reparam (m : Fin k → ℤ) (f : Components (Input k) E A d) (g : F → E)
    (y : F) : taylor m (reparam f g) y = taylor m f (g y) :=
  tsum_congr fun j => blockTerm_reparam m f g j y

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set E} {Q : Set F}

/-- Pull back joint local extensions along a parameter map with local smooth
ambient extensions. Each extension acts by the identity on the simplex. -/
theorem localCoefficients_reparam (f : Components I E A d) (g : F → E)
    (hf : LocalCoefficients (r := fun a : I × Fin (d + 1) => a.2.val) P (positiveForm f))
    (hg : MapsTo g Q P)
    (hs : ∀ y ∈ Q, ∃ (U : Set F) (G : F → E), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ EqOn g G (Q ∩ U)) :
    LocalCoefficients (r := fun a : I × Fin (d + 1) => a.2.val) Q
      (positiveForm (reparam f g)) := by
  intro a y hy
  obtain ⟨U, G, hU, hyU, hG, he⟩ := hs y.1 hy.1
  let D : Set (F × Times (d + 1)) := Prod.fst ⁻¹' U
  let H : F × Times (d + 1) → E × Times (d + 1) := fun z => (G z.1, z.2)
  have hD : IsOpen D := hU.preimage continuous_fst
  have hH : ContDiffOn ℝ ∞ H D :=
    (hG.comp contDiffOn_fst (fun _ hz => hz)).prodMk contDiffOn_snd
  have agree (z : F × Times (d + 1)) (hz : z ∈ Q ×ˢ ordered (d + 1)) (h : z ∈ D) :
      H z = (g z.1, z.2) := Prod.ext (he ⟨hz.1, h⟩).symm rfl
  have maps : MapsTo H ((Q ×ˢ ordered (d + 1)) ∩ D) (P ×ˢ ordered (d + 1)) := by
    intro z hz
    rw [agree z hz.1 hz.2]
    exact ⟨hg hz.1.1, hz.1.2⟩
  obtain ⟨V, w, hV, hyV, hw, hwf⟩ := hf a (H y) (maps ⟨hy, hyU⟩)
  refine ⟨D ∩ H ⁻¹' V, w ∘ H, hH.continuousOn.isOpen_inter_preimage hD hV, ⟨hyU, hyV⟩,
    hw.comp (hH.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  intro z hz
  change positiveForm f a (g z.1, z.2) = w (H z)
  rw [← agree z hz.1 hz.2.1]
  exact hwf ⟨maps ⟨hz.1, hz.2.1⟩, hz.2.2⟩

end GlobalResolutions.Kernel.Twist
