module

public import Resolution.Quadratic.Minimal
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Vanishing of Tor by exactness after a change of rings

If a resolution by finite free modules stays exact over an algebra `S`, then the positive `Tor`
groups of `S` and the resolved module vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}

/-- The tensor product with an algebra `S` of the map given by a matrix over `R` is the map given by
the image of the matrix over `S`. -/
private theorem tor_mulVecLin_comp_piScalarRight {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (S : Type) [CommRing S] [Algebra R S] :
    (A.map (algebraMap R S)).mulVecLin.restrictScalars R ∘ₗ
        (TensorProduct.piScalarRight R R S (Fin n)).toLinearMap =
      (TensorProduct.piScalarRight R R S (Fin m)).toLinearMap ∘ₗ A.mulVecLin.lTensor S := by
  refine TensorProduct.ext' fun s v ↦ funext fun a ↦ ?_
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_assoc]

/-- If two matrices over `R` give an exact sequence over the algebra `S`, then the tensor products
with `S` of their linear maps form an exact sequence. -/
private theorem tor_exact_lTensor {a b e : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin e) R} {S : Type} [CommRing S] [Algebra R S]
    (exS : Function.Exact (B.map (algebraMap R S)).mulVec (A.map (algebraMap R S)).mulVec) :
    Function.Exact (B.mulVecLin.lTensor S) (A.mulVecLin.lTensor S) :=
  (Function.Exact.iff_of_ladder_linearEquiv (tor_mulVecLin_comp_piScalarRight B S)
    (tor_mulVecLin_comp_piScalarRight A S)).mp exS

/-- Let `M` be the image of the first matrix of an exact sequence of finite free modules over `R`.
If the sequence stays exact over the `R`-algebra `S`, then `Torᵢ(S, M) = 0` for `i > 0`. -/
theorem isZero_tor_of_exact (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (S : Type) [CommRing S] [Algebra R S]
    (exS : ∀ i, Function.Exact ((D (i + 1)).map (algebraMap R S)).mulVec
      ((D i).map (algebraMap R S)).mulVec) (i : ℕ) :
    IsZero (((Tor (ModuleCat R) (i + 1)).obj (ModuleCat.of R S)).obj
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin))) := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R S)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (freeComplex D ex)
  have d_eq (j : ℕ) : K.d (j + 1) j = ModuleCat.ofHom ((D (j + 1)).mulVecLin.lTensor S) := by
    change F.map ((freeComplex D ex).d (j + 1) j) = _
    rw [freeComplex_d]
    rfl
  refine IsZero.of_iso ?_ ((freeResolution D ex).isoLeftDerivedObj F (i + 1))
  refine (K.exactAt_iff_isZero_homology (i + 1)).mp ?_
  rw [K.exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro v hv
  obtain ⟨w, hw⟩ := (tor_exact_lTensor (exS (i + 1)) v).mp
    ((congrArg (fun f ↦ f.hom v) (d_eq i)).symm.trans hv)
  exact ⟨w, (congrArg (fun f ↦ f.hom w) (d_eq (i + 1))).trans hw⟩

end Resolution
