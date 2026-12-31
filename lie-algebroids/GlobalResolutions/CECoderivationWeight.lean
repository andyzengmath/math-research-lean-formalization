module

public import GlobalResolutions.CECoderivation

@[expose] public section

/-!
# The degree of the cogenerator component
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem hasWeightShift_iff_wordValue (a : ℤ) (D : Module.End ℝ (Split ℝ G)) :
    HasWeightShift G a D ↔ ∀ w : List (Σ i, G i),
      Homogeneous ℝ G (inputWeight w + a) (D (wordValue ℝ w)) := by
  constructor
  · exact fun h w => h (wordValue_homogeneous ℝ w)
  · intro h d z hz
    refine hz.word_induction (P := fun p x => Homogeneous ℝ G (p + a) (D x)) ?_ h ?_ ?_
    · intro p
      rw [map_zero]
      exact .zero _
    · intro c _ _ hx
      rw [map_smul]
      exact hx.smul c
    · intro _ _ _ hx hy
      rw [map_add]
      exact hx.add hy

variable {G} {a : ℤ} {D : Module.End ℝ (Split ℝ G)}

theorem HasWeightShift.cogenerators (h : HasWeightShift G a D) :
    HasWeightShift G a ((linearPart ℝ G).comp ((cogeneratorProjection ℝ G).comp D)) := by
  intro d z hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linearPart_cogeneratorProjection]
  exact arityProjection_homogeneous ℝ G 1 (h hz)

theorem HasWeightShift.map_one_of_neg (h : HasWeightShift G a D) (ha : a < 0) :
    D 1 = 0 :=
  (h homogeneous_one).neg (by rwa [zero_add])

end GlobalResolutions.Kernel.CE
