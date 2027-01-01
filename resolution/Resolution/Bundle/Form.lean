module

public import Resolution.Bundle.Fibres
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Smooth families of symmetric bilinear forms on the fibres of a vector bundle

A smooth section `B` of the bundle `Sym² W^*` has a matrix of smooth functions in every frame of
`W`. So it defines the exterior dg model of Proposition 9.3 over every parametrized part of the
bundle, and the restriction to a fibre is a map of strict dg Lie algebroids.
-/

@[expose] public section

noncomputable section

open Bundle MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

variable (E F W) in
/-- A smooth family of symmetric bilinear forms on the fibres of the vector bundle `W`, that is, a
smooth section of the bundle `Sym² W^*`. -/
structure FibreForm where
  /-- The bilinear form on the fibre over `s`. -/
  form : ∀ s, W s →L[ℝ] W s →L[ℝ] ℝ
  symm : ∀ s (u v : W s), form s u v = form s v u
  contMDiff : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ fun s ↦
    TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun s ↦ W s →L[ℝ] W s →L[ℝ] ℝ) s (form s)

/-- The forms have corank at most one: the vectors that are orthogonal to the whole fibre form a
space of dimension at most one in every fibre. -/
def FibreForm.CorankLEOne (B : FibreForm E F W) : Prop :=
  ∀ s, Module.finrank ℝ (LinearMap.ker (B.form s : W s →ₗ[ℝ] W s →L[ℝ] ℝ)) ≤ 1

/-- The value of a smooth family of forms on two smooth families of vectors is smooth. -/
theorem FibreForm.contMDiffWithinAt (B : FibreForm E F W) {K H M : Type} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [TopologicalSpace H] {I : ModelWithCorners ℝ K H} [TopologicalSpace M]
    [ChartedSpace H M] {b : M → S} {v w : ∀ x, W (b x)} {s : Set M} {x : M}
    (hv : ContMDiffWithinAt I (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (fun y ↦ (⟨b y, v y⟩ : TotalSpace F W)) s x)
    (hw : ContMDiffWithinAt I (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ (⟨b y, w y⟩ : TotalSpace F W)) s x) :
    ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ B.form (b y) (v y) (w y)) s x := by
  have hb : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ b s x := (contMDiffWithinAt_totalSpace_iff.mp hv).1
  have : ContMDiffWithinAt I (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (fun y ↦
      TotalSpace.mk' ℝ (E := Bundle.Trivial S ℝ) (b y) (B.form (b y) (v y) (w y))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (B.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hb) hv hw
  exact (contMDiffWithinAt_totalSpace_iff.mp this).2

variable [FiniteDimensional ℝ F]

namespace Parametrization

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Parametrization E F W E')
  (B : FibreForm E F W)

/-- The form on the fibre over `κ.base z`, in the frame of the parametrization. -/
def bilinear (z : E') :
    Coord (Module.finrank ℝ F) →ₗ[ℝ] Coord (Module.finrank ℝ F) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y y' ↦ B.form (κ.base z) (coframeMap κ.triv (κ.base z) y)
    (coframeMap κ.triv (κ.base z) y')) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) fun _ _ _ ↦ by simp

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

/-- The matrix of a smooth family of forms in the frame of a parametrization. -/
def matrix : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) (smoothOn κ.domain) :=
  fun i j ↦ ⟨fun z ↦ κ.bilinear B z (Pi.single i 1) (Pi.single j 1), by
    have smooth (y : Coord (Module.finrank ℝ F)) : ContMDiffOn 𝓘(ℝ, E') (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun z ↦ (⟨κ.base z, coframeMap κ.triv (κ.base z) y⟩ : TotalSpace F W)) κ.domain :=
      κ.contMDiffOn_point.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun _ hz ↦ hz
    exact ⟨fun z ↦ κ.bilinear B z (Pi.single i 1) (Pi.single j 1), contMDiffOn_iff_contDiffOn.mp
      fun z hz ↦ B.contMDiffWithinAt (smooth _ z hz) (smooth _ z hz), fun _ ↦ rfl⟩⟩

theorem map_matrix (z : κ.domain) :
    (κ.matrix B).map (evalAt z) = LinearMap.toMatrix₂' ℝ (κ.bilinear B z) :=
  Matrix.ext fun i j ↦ (LinearMap.toMatrix₂'_apply (R := ℝ) (κ.bilinear B z) i j).symm

/-- The values of the forms, computed with the matrix. -/
theorem form_coframeMap (z : κ.domain) (y y' : Coord (Module.finrank ℝ F)) :
    B.form (κ.base z) (coframeMap κ.triv (κ.base z) y) (coframeMap κ.triv (κ.base z) y') =
      y ⬝ᵥ (κ.matrix B).map (evalAt z) *ᵥ y' := by
  rw [map_matrix, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  rfl

theorem isSymm_matrix : (κ.matrix B).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ Subtype.ext (funext fun _ ↦ B.symm _ _ _)

/-- If the forms on the fibres have corank at most one, then so do their matrices. -/
theorem corankLEOne_matrix {B : FibreForm E F W} (hB : B.CorankLEOne) :
    Resolution.CorankLEOne (κ.matrix B) := by
  intro z
  let M := (κ.matrix B).map (evalAt z)
  let K := LinearMap.ker (B.form (κ.base z) : W (κ.base z) →ₗ[ℝ] W (κ.base z) →L[ℝ] ℝ)
  have hz := κ.maps z z.2
  -- the kernel of the matrix is mapped to the kernel of the form
  have mem (y : LinearMap.ker M.mulVecLin) : coframeMap κ.triv (κ.base z) y ∈ K := by
    refine LinearMap.mem_ker.mpr (ContinuousLinearMap.ext fun w ↦ ?_)
    have := κ.form_coframeMap B z (frameMap κ.triv (κ.base z) w) y
    rw [coframeMap_frameMap hz, show (κ.matrix B).map (evalAt z) *ᵥ y.1 = 0 from y.2,
      dotProduct_zero] at this
    exact (B.symm _ _ _).trans this
  have := VectorBundle.finiteDimensional ℝ F W (κ.base z)
  have le : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ Module.finrank ℝ K :=
    LinearMap.finrank_le_finrank_of_injective
      (f := ((coframeMap κ.triv (κ.base z)).domRestrict _).codRestrict K mem) fun y y' h ↦ by
        refine Subtype.ext ?_
        rw [← frameMap_coframeMap hz y.1, ← frameMap_coframeMap hz y'.1]
        exact congrArg _ (congrArg Subtype.val h)
  have total := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at total
  have corank : Module.finrank ℝ K ≤ 1 := hB (κ.base z)
  change Module.finrank ℝ F ≤ M.rank + 1
  lia

/-- The exterior dg model of Proposition 9.3 over the trivial bundle of a parametrization. -/
def algebroid : StrictDGLieAlgebroid ℝ (smoothOn (tube κ.domain (Module.finrank ℝ F)))
    (exteriorTail (smoothOn (tube κ.domain (Module.finrank ℝ F))) (Module.finrank ℝ F)) :=
  (quadraticDataOn (κ.isSymm_matrix B) fst_mem_of_mem_tube).algebroid

/-- The exterior dg model of Proposition 9.3 over a single fibre, in the frame of the preferred
trivialization. -/
def _root_.Resolution.fibreAlgebroid (s : S) :
    StrictDGLieAlgebroid ℝ (smoothOn (fibreTube (Module.finrank ℝ F)))
      (exteriorTail (smoothOn (fibreTube (Module.finrank ℝ F))) (Module.finrank ℝ F)) :=
  (atPoint E F W s).algebroid B

/-- The restriction to a fibre is a map of strict dg Lie algebroids. -/
theorem isMap_restrictVector {z : E'} (hz : z ∈ κ.domain) :
    (κ.algebroid B).IsMap (fibreAlgebroid B (κ.base z)) (tailMap (κ.restrictVector hz)) := by
  refine (isMap_pullVector (κ.isSymm_matrix B) ((atPoint E F W (κ.base z)).isSymm_matrix B)
    fst_mem_of_mem_tube fst_mem_of_mem_tube contDiffOn_const (fun _ _ ↦ hz)
    (κ.constantMatrix_transition hz) fun s hs ↦ ?_).algebroid
  have transition : (constantMatrix (κ.transition z)).map (evalAt s) = κ.transition z :=
    Matrix.ext fun _ _ ↦ rfl
  rw [transition]
  -- the two bilinear forms agree
  refine Matrix.ext_iff_mulVec.mpr fun y' ↦ dotProduct_eq _ _ fun y ↦ ?_
  rw [dotProduct_comm _ y, dotProduct_comm _ y, ← form_coframeMap, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← form_coframeMap,
    transition_mulVec, transition_mulVec, coframeMap_frameMap (κ.maps z hz),
    coframeMap_frameMap (κ.maps z hz)]
  rfl

end Parametrization

end Resolution
