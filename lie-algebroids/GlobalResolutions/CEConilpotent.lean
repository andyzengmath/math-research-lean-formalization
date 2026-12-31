module

public import GlobalResolutions.CECoproductGrading
public import GlobalResolutions.CELowDegrees
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

/-!
# Conilpotence of the real suspension
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

universe u

variable {G : ℕ → Type u}

variable [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (G) in
/-- Remove the empty word by projecting along the coaugmentation. -/
def augmentationProjection : Module.End ℝ (Split ℝ G) :=
  LinearMap.id - (Algebra.linearMap ℝ (Split ℝ G)).comp (constantTerm ℝ G).toLinearMap

theorem augmentationProjection_eq_zero {d : ℤ} {x : Split ℝ G}
    (hx : Homogeneous ℝ G d x) (hd : d ≤ 0) : augmentationProjection G x = 0 := by
  rcases hd.eq_or_lt with h | h
  · change x - algebraMap ℝ (Split ℝ G) (constantTerm ℝ G x) = 0
    rw [hx.constant h, sub_self]
  · rw [hx.neg h, map_zero]

variable (G) in
/-- The left-associated tensor product of `n + 1` copies of the real input. -/
def tensorOutputs : ℕ → ModuleCat.{u} ℝ :=
  Nat.rec (motive := fun _ => ModuleCat.{u} ℝ) (ModuleCat.of ℝ (Split ℝ G))
    (fun _ M => ModuleCat.of ℝ (M ⊗[ℝ] Split ℝ G))

variable (G) in
/-- Project off the empty word in every output of the iterated coproduct. -/
def projectedIterate : (n : ℕ) → Split ℝ G →ₗ[ℝ] tensorOutputs G n :=
  Nat.rec (motive := fun n => Split ℝ G →ₗ[ℝ] tensorOutputs G n)
    (augmentationProjection G)
    (fun _ F => (TensorProduct.map F (augmentationProjection G)).comp (coproduct G))

theorem projectedIterate_eq_zero_of_lt (n : ℕ) {d : ℤ} {x : Split ℝ G}
    (hx : Homogeneous ℝ G d x) (hd : d < (n : ℤ) + 1) : projectedIterate G n x = 0 := by
  induction n generalizing d x with
  | zero => exact augmentationProjection_eq_zero hx (by omega)
  | succ n ih =>
    change TensorProduct.map (projectedIterate G n) (augmentationProjection G) (coproduct G x) = 0
    refine tensorPart_induction (P := fun z =>
      TensorProduct.map (projectedIterate G n) (augmentationProjection G) z = 0)
      (coproduct_mem_tensorPart hx) ?_ ?_
    · intro i j u v hu hv he
      rw [TensorProduct.map_tmul]
      by_cases hj : j ≤ 0
      · rw [augmentationProjection_eq_zero hv hj, TensorProduct.tmul_zero]
      · rw [ih hu (by omega), TensorProduct.zero_tmul]
    · intro u v hu hv
      rw [map_add, hu, hv, zero_add]

/-- Each input has a finite bound valid for every higher projected iterate. -/
theorem coproduct_conilpotent (x : Split ℝ G) :
    ∃ N : ℕ, ∀ n ≥ N, projectedIterate G n x = 0 := by
  induction x using (grading ℝ G).grade.induction with
  | hom d x hx =>
    refine ⟨d.toNat, fun n hn => ?_⟩
    exact projectedIterate_eq_zero_of_lt n ((mem_grading ℝ G).mp hx) (by omega)
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨max m k, fun n hn => ?_⟩
    obtain ⟨hmn, hkn⟩ := max_le_iff.mp hn
    rw [map_add, hm n hmn, hk n hkn, zero_add]

end GlobalResolutions.Kernel.CE
