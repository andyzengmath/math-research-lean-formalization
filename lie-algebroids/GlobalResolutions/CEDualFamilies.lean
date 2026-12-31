module

public import GlobalResolutions.TensorReconstruction
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Dual families in all the suspended slots

Finiteness is required separately in each slot. The same two families
reconstruct both inputs and dual labels.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

/-- A single choice of finite families reconstructs both vectors and dual labels. -/
theorem exists_dual_families [∀ i, Module.Finite A (E i)] [∀ i, Module.Projective A (E i)] :
    ∃ (m : ℕ → ℕ) (u : ∀ i, Fin (m i) → E i) (l : ∀ i, Fin (m i) → (E i →ₗ[A] A)),
      (∀ i x, (∑ k, l i k x • u i k) = x) ∧
        ∀ i (f : E i →ₗ[A] A), (∑ k, f (u i k) • l i k) = f := by
  choose m r s _ _ hs using fun i => Module.Finite.exists_comp_eq_id_of_projective A (E i)
  refine ⟨m, fun i k => r i (Pi.single k 1), fun i k => (LinearMap.proj k).comp (s i),
    ?_, fun i f => (dual_eq_sum_proj (hs i) f).symm⟩
  intro i x
  have hx : (∑ k, s i x k • Pi.single k (1 : A)) = s i x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have h := congrArg (r i) hx
  simp only [map_sum, map_smul] at h
  exact h.trans (LinearMap.congr_fun (hs i) x)

end GlobalResolutions.Kernel.CE
