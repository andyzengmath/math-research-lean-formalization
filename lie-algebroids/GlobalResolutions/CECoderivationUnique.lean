module

public import GlobalResolutions.CECoderivation
import GlobalResolutions.CEConilpotent
import GlobalResolutions.CECounit
import GlobalResolutions.CEPrimitives

@[expose] public section

/-!
# Uniqueness of a signed coderivation with prescribed cogenerator projection
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
variable {a : ℤ} {D E : Module.End ℝ (Split ℝ G)}

/-- If the maps agree below weight `d`, their difference at weight `d` is primitive. -/
private theorem CoderivationLaw.primitive_sub (hD : CoderivationLaw G a D)
    (hE : CoderivationLaw G a E) {d : ℤ} {z : Split ℝ G} (hz : Homogeneous ℝ G d z)
    (lower : ∀ ⦃i x⦄, Homogeneous ℝ G i x → i < d → D x = E x) :
    coproduct G (D z - E z) = (D z - E z) ⊗ₜ[ℝ] (1 : Split ℝ G) +
      (1 : Split ℝ G) ⊗ₜ[ℝ] (D z - E z) := by
  let η := Algebra.linearMap ℝ (Split ℝ G)
  let ε := (constantTerm ℝ G).toLinearMap
  let L := (TensorProduct.map (D - E) η).comp (ε.lTensor (Split ℝ G))
  let R := (TensorProduct.map ((weightSign G a).comp η) (D - E)).comp (ε.rTensor (Split ℝ G))
  have interchange := add_sub_add_comm (α := Split ℝ G ⊗[ℝ] Split ℝ G)
  -- The factor opposite the difference can be replaced by its constant term.
  have h : coderivationTensor G a D (coproduct G z) - coderivationTensor G a E (coproduct G z) =
      (L + R) (coproduct G z) := by
    refine tensorPart_induction (P := fun t =>
      coderivationTensor G a D t - coderivationTensor G a E t = (L + R) t)
      (coproduct_mem_tensorPart hz) ?_ ?_
    · intro i j x y hx hy hij
      simp only [L, R, LinearMap.sub_apply, LinearMap.add_apply, coderivationTensor_tmul,
        LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul]
      rw [interchange, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
      refine congrArg₂ (· + ·) ?_ ?_
      · rcases le_or_gt j 0 with hj | hj
        · have hy' : y = η (ε y) := sub_eq_zero.mp (augmentationProjection_eq_zero hy hj)
          rw [← hy']
        · rw [lower hx (by omega), sub_self, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
      · rcases le_or_gt i 0 with hi | hi
        · have hx' : x = η (ε x) := sub_eq_zero.mp (augmentationProjection_eq_zero hx hi)
          rw [← hx']
        · rw [lower hy (by omega), sub_self, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    · intro u v hu hv
      rw [map_add, map_add, map_add, interchange, hu, hv]
  rw [map_sub, hD, hE, h]
  simp only [L, R, η, ε, LinearMap.add_apply, LinearMap.comp_apply, lTensor_constantTerm_coproduct,
    rTensor_constantTerm_coproduct, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
    weightSign_one, LinearMap.sub_apply]

/-- A signed coderivation is determined by its cogenerator projection,
including on the empty word. -/
theorem CoderivationLaw.ext (hD : CoderivationLaw G a D) (hE : CoderivationLaw G a E)
    (h : ∀ z, cogeneratorProjection ℝ G (D z) = cogeneratorProjection ℝ G (E z)) : D = E := by
  have aux (n : ℕ) {d : ℤ} {x : Split ℝ G} (hx : Homogeneous ℝ G d x) (hd : d < n) :
      D x = E x := by
    induction n generalizing d x with
    | zero => rw [hx.neg (by omega), map_zero, map_zero]
    | succ n ih =>
      apply sub_eq_zero.mp
      refine primitive_eq_of_projection_eq G (hD.primitive_sub hE hx ?_) ?_ ?_
      · intro i y hy hi
        exact ih hy (by omega)
      · rw [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]
      · rw [map_sub, h, sub_self, map_zero]
  apply LinearMap.ext
  intro z
  induction z using (grading ℝ G).grade.induction with
  | hom d x hx => exact aux (d.toNat + 1) ((mem_grading ℝ G).mp hx) (by omega)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end GlobalResolutions.Kernel.CE
