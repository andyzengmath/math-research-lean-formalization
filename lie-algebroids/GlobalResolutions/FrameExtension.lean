module

public import GlobalResolutions.BarCombine
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Smooth extensions for matrix frames

Finitely many entries extend on a common open set. Inversion uses its
open subset where the extended matrix is a unit.
-/

open Set
open scoped ContDiff Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {E F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section Linear

variable [NormedAddCommGroup R] [NormedSpace ℝ R] {S T : Set E} {V : Set F} {u : E → R}

theorem extends_const (a : R) : Extends S (fun _ => a) :=
  ⟨univ, fun _ => a, isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ => rfl⟩

theorem Extends.mono (hu : Extends S u) (h : T ⊆ S) : Extends T u := by
  obtain ⟨U, g, ho, hs, hg, he⟩ := hu
  exact ⟨U, g, ho, h.trans hs, hg, he.mono h⟩

theorem Extends.comp {g : F → R} {f : E → F} (hg : Extends V g) (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f S V) : Extends S (g ∘ f) := by
  obtain ⟨U, h, ho, hv, hh, he⟩ := hg
  exact ⟨f ⁻¹' U, h ∘ f, ho.preimage hf.continuous, fun _ hz => hv (hm hz),
    hh.comp hf.contDiffOn (mapsTo_preimage f U), fun _ hz => he (hm hz)⟩

end Linear

variable [NormedRing R] [NormedAlgebra ℝ R] {S : Set E} {u : E → R}

/-- Unit values on the original set suffice for a smooth inverse there. -/
theorem Extends.inverse [CompleteSpace R] (hu : Extends S u) (hi : ∀ z ∈ S, IsUnit (u z)) :
    Extends S (fun z => Ring.inverse (u z)) := by
  obtain ⟨U, g, ho, hs, hg, he⟩ := hu
  have hinv : ContDiffOn ℝ ∞ Ring.inverse {a : R | IsUnit a} :=
    analyticOnNhd_inverse.contDiffOn Units.isOpen.uniqueDiffOn
  refine ⟨U ∩ g ⁻¹' {a : R | IsUnit a}, Ring.inverse ∘ g,
    hg.continuousOn.isOpen_inter_preimage ho Units.isOpen, ?_, hinv.comp_inter hg,
    fun _ hz => congrArg Ring.inverse (he hz)⟩
  exact fun z hz => ⟨hs hz, show IsUnit (g z) from (he hz) ▸ hi z hz⟩

/-- Assemble the ambient extensions of the entries of a rectangular matrix. -/
theorem extends_matrix {n m : Type*} [Fintype n] [Fintype m] {M : E → Matrix n m ℝ}
    (h : ∀ i j, Extends S (fun z => M z i j)) : Extends S M := by
  choose U g ho hs hg he using h
  let W := ⋂ i, ⋂ j, U i j
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (ho i)
  let L : (n → m → ℝ) →L[ℝ] Matrix n m ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have ha : ContDiffOn ℝ ∞ (fun z i j => g i j z) W :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (hg i j).mono ((iInter_subset _ i).trans (iInter_subset _ j))
  exact ⟨W, L ∘ (fun z i j => g i j z), hW, subset_iInter fun i => subset_iInter (hs i),
    ha.continuousLinearMap_comp L, fun _ hz => Matrix.ext fun i j => he i j hz⟩

/-- Evaluate a matrix extension at a fixed row and column. -/
theorem Extends.entry {n m : Type*} [Fintype n] [Fintype m] {M : E → Matrix n m ℝ}
    (h : Extends S M) (i : n) (j : m) : Extends S (fun z => M z i j) := by
  obtain ⟨U, g, ho, hs, hg, he⟩ := h
  let L : Matrix n m ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact ⟨U, L ∘ g, ho, hs, hg.continuousLinearMap_comp L, fun _ hz => congrArg L (he hz)⟩

/-- Rectangular products use a finite sum of entrywise products. -/
theorem Extends.matrix_mul {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]
    {M : E → Matrix n m ℝ} {N : E → Matrix m l ℝ} (hM : Extends S M) (hN : Extends S N) :
    Extends S (fun z => M z * N z) := by
  apply extends_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact extends_sum Finset.univ (fun k z => M z i k * N z k j)
    fun k _ => (hM.entry i k).mul (hN.entry k j)

end GlobalResolutions.Kernel.Bar
