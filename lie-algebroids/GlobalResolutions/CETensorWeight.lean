module

public import GlobalResolutions.CESuspendedWords
public import GlobalResolutions.CEGrading
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

/-!
# Total weight on the tensor square of the real input
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

universe u

variable {G : ℕ → Type u}

variable [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Test an additive identity on tensors with both factors homogeneous. -/
@[elab_as_elim]
theorem gradedTensor_induction {P : Split ℝ G ⊗[ℝ] Split ℝ G → Prop}
    (t : Split ℝ G ⊗[ℝ] Split ℝ G)
    (tmul : ∀ (i j : ℤ) (x y : Split ℝ G),
      Homogeneous ℝ G i x → Homogeneous ℝ G j y → P (x ⊗ₜ[ℝ] y))
    (add : ∀ u v, P u → P v → P (u + v)) : P t := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => exact add u v hu hv
  | tmul x y =>
    induction x using (grading ℝ G).grade.induction with
    | add u v hu hv =>
      rw [TensorProduct.add_tmul]
      exact add _ _ hu hv
    | hom i x hx =>
      induction y using (grading ℝ G).grade.induction with
      | add u v hu hv =>
        rw [TensorProduct.tmul_add]
        exact add _ _ hu hv
      | hom j y hy =>
        exact tmul i j x y ((mem_grading ℝ G).mp hx) ((mem_grading ℝ G).mp hy)

variable (G) in
/-- The total weight space in the tensor square of the real input. -/
def tensorPart (d : ℤ) : Submodule ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) :=
  Submodule.span ℝ {z | ∃ (i j : ℤ) (x y : Split ℝ G),
    Homogeneous ℝ G i x ∧ Homogeneous ℝ G j y ∧ i + j = d ∧ z = x ⊗ₜ[ℝ] y}

theorem tmul_mem_tensorPart {i j : ℤ} {x y : Split ℝ G}
    (hx : Homogeneous ℝ G i x) (hy : Homogeneous ℝ G j y) :
    x ⊗ₜ[ℝ] y ∈ tensorPart G (i + j) :=
  Submodule.subset_span ⟨i, j, x, y, hx, hy, rfl, rfl⟩

/-- In a fixed weight, test homogeneous pure tensors and sums. -/
@[elab_as_elim]
theorem tensorPart_induction {d : ℤ} {P : Split ℝ G ⊗[ℝ] Split ℝ G → Prop}
    {z : Split ℝ G ⊗[ℝ] Split ℝ G} (hz : z ∈ tensorPart G d)
    (tmul : ∀ (i j : ℤ) (x y : Split ℝ G), Homogeneous ℝ G i x →
      Homogeneous ℝ G j y → i + j = d → P (x ⊗ₜ[ℝ] y))
    (add : ∀ u v, P u → P v → P (u + v)) : P z := by
  suffices h : ∀ a : ℝ, P (a • z) by simpa only [one_smul] using h 1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, x, y, hx, hy, he, rfl⟩ := hz
    intro a
    rw [TensorProduct.smul_tmul']
    exact tmul i j _ y (hx.smul a) hy he
  | zero =>
    intro a
    simpa only [smul_zero, TensorProduct.zero_tmul] using
      tmul 0 d 0 0 (.zero _) (.zero _) (zero_add d)
  | add u v _ _ hu hv =>
    intro a
    rw [smul_add]
    exact add _ _ (hu a) (hv a)
  | smul a u _ hu =>
    intro r
    rw [smul_smul]
    exact hu _

variable (G) in
/-- Simultaneous dilation of both factors separates the total weights. -/
theorem tensorPart_internal : DirectSum.IsInternal (tensorPart G) := by
  let D := (dilation ℝ G).toLinearMap
  refine weights_internal (V := Split ℝ G ⊗[ℝ] Split ℝ G) (tensorPart G)
    (TensorProduct.map D D) ?_ ?_
  · intro d z hz
    refine tensorPart_induction (P := fun t => TensorProduct.map D D t = (2 : ℝ) ^ d • t) hz ?_ ?_
    · intro i j x y hx hy he
      unfold D
      rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        dilation_apply ℝ G hx, dilation_apply ℝ G hy, TensorProduct.smul_tmul_smul,
        ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), he]
    · intro x y hx hy
      rw [map_add, hx, hy, smul_add]
  · refine Submodule.eq_top_iff'.mpr fun z => ?_
    induction z using gradedTensor_induction with
    | add u v hu hv => exact add_mem hu hv
    | tmul i j x y hx hy =>
      exact Submodule.mem_iSup_of_mem (i + j) (tmul_mem_tensorPart hx hy)

end GlobalResolutions.Kernel.CE
