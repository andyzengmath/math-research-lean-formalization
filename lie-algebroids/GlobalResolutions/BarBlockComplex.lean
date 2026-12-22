module

public import GlobalResolutions.BarMatrixCoeffBlock
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Vertex complexes of a graded matrix block

The degree spaces are coordinate subspaces of the ambient frame. The
vertex differential and both directions of edge transport act on columns
by matrix multiplication. The object projector acts as the identity on
each of these subspaces.
-/

open CategoryTheory
open GlobalResolutions.Kernel.Twist.Grading

noncomputable section

namespace GlobalResolutions.Kernel.Bar

universe u

variable {n : Type u} {l : ℕ}

/-- Columns supported on the coordinates of object `a` in degree `i`. -/
def blockSpace (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1)) (i : ℤ) :
    Submodule ℝ (n → ℝ) where
  carrier := {v | ∀ r, v r ≠ 0 → obj r = a ∧ grade r = i}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro v w hv hw r h
    by_cases hr : v r = 0
    · exact hw r (by simpa [hr] using h)
    · exact hv r hr
  smul_mem' := by
    intro t v hv r h
    exact hv r (fun hr => h (by simp [hr]))

variable [Fintype n] {obj : n → Fin (l + 1)} {grade : n → ℤ} {a : Fin (l + 1)}

/-- Restrict a homogeneous matrix to a map of coordinate subspaces. -/
def blockLinear {M : Matrix n n ℝ} {t : ℤ}
    (hM : M ∈ matrixBlock obj a a) (hg : M ∈ shift obj grade 0 t)
    (i : ℤ) {j : ℤ} (hij : i + t = j) :
    blockSpace obj grade a i →ₗ[ℝ] blockSpace obj grade a j :=
  M.mulVecLin.restrict fun v hv => by
    intro r h
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum] at h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hm := left_ne_zero_of_mul hc
    have hdeg := (hg r c hm).2
    have hvdeg := (hv c (right_ne_zero_of_mul hc)).2
    exact ⟨(hM r c hm).1, by omega⟩

theorem projector_mulVec [DecidableEq n] {i : ℤ} (v : blockSpace obj grade a i) :
    (projector obj a).mulVec v.val = v.val := by
  funext r
  rw [projector, Matrix.mulVec_diagonal]
  by_cases h : v.val r = 0
  · rw [h, mul_zero]
  · rw [ite_eq_left (v.property r h).1, one_mul]

/-- The matrix conditions for a differential on a single summand. -/
structure BlockDifferential (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1))
    (D : Matrix n n ℝ) : Prop where
  block : D ∈ matrixBlock obj a a
  degree : D ∈ shift obj grade 0 1
  square : D * D = 0

variable {D : Matrix n n ℝ} (hD : BlockDifferential obj grade a D)

/-- The cochain complex of the chosen object at a vertex. -/
def blockComplex : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of ℝ (blockSpace obj grade a i))
    (fun i => ModuleCat.ofHom (blockLinear hD.block hD.degree i rfl)) fun _ => by
      apply ConcreteCategory.hom_ext
      intro v
      apply Subtype.ext
      change D.mulVec (D.mulVec v.val) = 0
      rw [Matrix.mulVec_mulVec, hD.square, Matrix.zero_mulVec]

theorem blockComplex_d (i : ℤ) :
    (blockComplex hD).d i (i + 1) = ModuleCat.ofHom (blockLinear hD.block hD.degree i rfl) :=
  CochainComplex.of_d (fun j => ModuleCat.of ℝ (blockSpace obj grade a j))
    (fun j => ModuleCat.ofHom (blockLinear hD.block hD.degree j rfl)) i

theorem blockComplex_d_apply (i : ℤ) (v : blockSpace obj grade a i) :
    ((blockComplex hD).d i (i + 1) v).1 = D.mulVec v.val := by
  rw [blockComplex_d]
  rfl

variable {D₀ D₁ R S : Matrix n n ℝ}
    (h₀ : BlockDifferential obj grade a D₀) (h₁ : BlockDifferential obj grade a D₁)
    (hR : R ∈ matrixBlock obj a a) (hgR : R ∈ shift obj grade 0 0)
    (hS : S ∈ matrixBlock obj a a) (hgS : S ∈ shift obj grade 0 0)

/-- An intertwiner acts from the last vertex to the first. -/
def blockComplexMap (hRD : R * D₁ = D₀ * R) : blockComplex h₁ ⟶ blockComplex h₀ :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (blockLinear hR hgR i (add_zero i))) fun _ => by
    rw [blockComplex_d, blockComplex_d]
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change R.mulVec (D₁.mulVec v.val) = D₀.mulVec (R.mulVec v.val)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRD]

theorem blockComplexMap_apply (hRD : R * D₁ = D₀ * R) (i : ℤ) (v : blockSpace obj grade a i) :
    ((blockComplexMap h₀ h₁ hR hgR hRD).f i v).1 = R.mulVec v.val := rfl

variable [DecidableEq n]

/-- Composition of the two block maps acts as the identity in every degree. -/
theorem blockComplexMap_comp (hSR : S * R = projector obj a)
    (hRD : R * D₁ = D₀ * R) (hSD : S * D₀ = D₁ * S) :
    blockComplexMap h₀ h₁ hR hgR hRD ≫ blockComplexMap h₁ h₀ hS hgS hSD = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  change S.mulVec (R.mulVec v.val) = v.val
  rw [Matrix.mulVec_mulVec, hSR]
  exact projector_mulVec v

variable (hRS : R * S = projector obj a) (hSR : S * R = projector obj a)
    (hRD : R * D₁ = D₀ * R) (hSD : S * D₀ = D₁ * S)

/-- Mutually inverse block matrices give a chain isomorphism of vertex complexes. -/
@[simps hom inv]
def blockComplexIso : blockComplex h₁ ≅ blockComplex h₀ where
  hom := blockComplexMap h₀ h₁ hR hgR hRD
  inv := blockComplexMap h₁ h₀ hS hgS hSD
  hom_inv_id := blockComplexMap_comp h₀ h₁ hR hgR hS hgS hSR hRD hSD
  inv_hom_id := blockComplexMap_comp h₁ h₀ hS hgS hR hgR hRS hSD hRD

include hS hgS hRS hSR hSD in
theorem blockComplexMap_quasiIso : QuasiIso (blockComplexMap h₀ h₁ hR hgR hRD) :=
  inferInstanceAs (QuasiIso (blockComplexIso h₀ h₁ hR hgR hS hgS hRS hSR hRD hSD).hom)

end GlobalResolutions.Kernel.Bar
