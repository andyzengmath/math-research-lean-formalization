module

public import GlobalResolutions.CETensorPair
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Pi

@[expose] public section

/-!
# Reconstruction from dual evaluations

For a finite projective module, lifting the values on all dual labels
through a linear injection recovers a unique tensor. A finite free
splitting reduces the range test to its coordinate labels.
-/

open scoped TensorProduct

namespace GlobalResolutions.Kernel.CE

variable {A G M N : Type*} [CommRing A]
    [AddCommGroup G] [Module A G] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]

theorem existsUnique_tensorPair_iff [Module.Finite A G] [Module.Projective A G]
    (e : M →ₗ[A] N) (he : Function.Injective e) (w : (G →ₗ[A] A) →ₗ[A] N) :
    (∃! t : G ⊗[A] M, ∀ l, e (tensorPair A G M t l) = w l) ↔
      ∀ l, w l ∈ LinearMap.range e := by
  constructor
  · rintro ⟨t, ht, _⟩ l
    exact ⟨_, ht l⟩
  · intro hw
    obtain ⟨t, ht⟩ := (tensorPair A G M).surjective
      (LinearMap.codRestrictOfInjective w e he hw)
    have h : ∀ l, e (tensorPair A G M t l) = w l := by
      intro l
      rw [ht, LinearMap.codRestrictOfInjective_comp_apply]
    refine ⟨t, h, fun u hu => (tensorPair A G M).injective ?_⟩
    exact LinearMap.ext fun l => he ((hu l).trans (h l).symm)

variable {n : ℕ} {i : G →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] G}

theorem dual_eq_sum_proj (hi : r.comp i = LinearMap.id) (l : G →ₗ[A] A) :
    l = ∑ j, l (r (Pi.single j 1)) • (LinearMap.proj j).comp i := by
  apply LinearMap.ext
  intro x
  have hx : (∑ j, i x j • Pi.single j (1 : A)) = i x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have hr : r (i x) = x := LinearMap.congr_fun hi x
  have h := congrArg l (congrArg r hx)
  rw [hr, map_sum, map_sum] at h
  rw [LinearMap.sum_apply]
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_comm _ _

theorem dual_map_eq_sum_proj (hi : r.comp i = LinearMap.id)
    (w : (G →ₗ[A] A) →ₗ[A] N) (l : G →ₗ[A] A) :
    w l = ∑ j, l (r (Pi.single j 1)) • w ((LinearMap.proj j).comp i) := by
  simpa only [map_sum, map_smul] using congrArg w (dual_eq_sum_proj hi l)

theorem dual_range_iff (hi : r.comp i = LinearMap.id)
    (e : M →ₗ[A] N) (w : (G →ₗ[A] A) →ₗ[A] N) :
    (∀ l, w l ∈ LinearMap.range e) ↔
      ∀ j, w ((LinearMap.proj j).comp i) ∈ LinearMap.range e := by
  refine ⟨fun h j => h _, fun h l => ?_⟩
  rw [dual_map_eq_sum_proj hi w l]
  exact Submodule.sum_mem _ fun j _ => (LinearMap.range e).smul_mem _ (h j)

end GlobalResolutions.Kernel.CE
