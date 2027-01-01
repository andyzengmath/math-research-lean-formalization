module

public import GlobalResolutions.BundleCochains
public import GlobalResolutions.Normalized
import GlobalResolutions.BarInputCochainSum

/-!
# Matrices of cochains with values in graded vector bundles

Let `(V a)`, for `a` in a finite set `ι`, be a family of graded vector bundles on `M`. Choose a
basis of each model space. For each point `y` of `M` the trivializations at `y` identify the fibres
at `y` with the model spaces, and so they give a basis of each fibre at `y`. In general these bases
do not depend continuously on `y`, which does not matter here. A linear map from a fibre of `V a` to
a fibre of `V b` becomes a matrix. We write it as the block at the place `(b, a)` of a square matrix
whose rows and columns are indexed by the triples of an index `a`, an index `i` of a bundle of
`V a`, and a basis vector of the model space of this bundle. The weight of a triple is the degree of
the bundle.

In this way the cochains with values in the linear maps from `V a` to `V b` correspond to the
cochains with values in the graded ring of matrices which are supported in one block. The product,
the differential, the identity cochain, the total degree, the normalization and the pull-back of
cochains correspond to the operations and conditions for cochains with values in a graded ring.

## Main definitions

* `GradedBundle.frame`, `GradedBundle.coord`: the basis of the fibre at `y` which is given by the
  trivializations at a point `y₀`, and the coordinates in this basis.
* `GradedBundle.matrixAt`: the matrix of a linear map between fibres in such bases.
* `GradedBundle.BlockIndex`, `GradedBundle.weight`: the triples and their weights.
* `BundleCochain.toMatrix`: the matrices of a cochain, in the bases at `y` which are given by the
  trivializations at the point `y` itself.

## Main results

* `BundleCochain.toMatrix_injective`: the matrices determine the cochain.
* `BundleCochain.toMatrix_conv`, `BundleCochain.toMatrix_differential`,
  `BundleCochain.toMatrix_one`, `BundleCochain.toMatrix_pullback`: the operations.
* `BundleCochain.toMatrix_mem_grade_iff`, `BundleCochain.toMatrix_mem_normalized_iff`: the total
  degree and the normalization.
* `BundleCochain.sum_toMatrix_one`: the sum of the identity cochains of the graded bundles of the
  family is the unit of the ring of matrix cochains.
* `BundleCochain.toMatrix_one_mul_val_apply`, `BundleCochain.mul_toMatrix_one_val_apply`:
  multiplication by an identity cochain keeps the rows or the columns which belong to one of the
  graded bundles.
-/

@[expose] public section

open Bundle CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

universe u v w

section Block

variable {ι : Type*} [DecidableEq ι] {m : ι → Type*}

/-- The matrix whose block at the place `(b, a)` is the given matrix and whose other blocks are
zero. The rows and columns are indexed by the pairs of an index `a` and an element of `m a`. -/
def blockAt (b a : ι) : Matrix (m b) (m a) ℝ →ₗ[ℝ] Matrix (Σ a, m a) (Σ a, m a) ℝ where
  toFun A := Matrix.of fun s t =>
    if h : s.1 = b ∧ t.1 = a then A (cast (congrArg m h.1) s.2) (cast (congrArg m h.2) t.2) else 0
  map_add' A B := by
    ext s t
    by_cases h : s.1 = b ∧ t.1 = a <;> simp [h]
  map_smul' c A := by
    ext s t
    by_cases h : s.1 = b ∧ t.1 = a <;> simp [h]

variable {a b c : ι}

@[simp] theorem blockAt_apply (A : Matrix (m b) (m a) ℝ) (s : m b) (t : m a) :
    blockAt b a A ⟨b, s⟩ ⟨a, t⟩ = A s t := by
  simp [blockAt]

theorem blockAt_apply_of_ne (A : Matrix (m b) (m a) ℝ) {s t : Σ a, m a}
    (h : s.1 ≠ b ∨ t.1 ≠ a) : blockAt b a A s t = 0 :=
  dite_eq_right (not_and_or.mpr h)

theorem blockAt_injective : Function.Injective (blockAt (m := m) b a) := by
  intro A B h
  ext s t
  rw [← blockAt_apply A, h, blockAt_apply]

/-- The identity matrix in the block at the place `(a, a)` is the projection to this block. -/
theorem blockAt_one [∀ a, DecidableEq (m a)] :
    blockAt a a (1 : Matrix (m a) (m a) ℝ) =
      Matrix.diagonal fun s => if s.1 = a then 1 else 0 := by
  ext s t
  by_cases h : s.1 = a ∧ t.1 = a
  · obtain ⟨s', s⟩ := s
    obtain ⟨t', t⟩ := t
    obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  · rw [blockAt_apply_of_ne _ (not_and_or.mp h), Matrix.diagonal_apply]
    split
    case isTrue hst =>
      subst hst
      rw [and_self] at h
      exact (ite_eq_right h).symm
    case isFalse => rfl

variable [Fintype ι]

theorem sum_blockAt_one [∀ a, DecidableEq (m a)] :
    ∑ a, blockAt a a (1 : Matrix (m a) (m a) ℝ) = 1 := by
  ext s t
  simp only [blockAt_one, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split <;> simp

variable [∀ a, Fintype (m a)]

theorem blockAt_mul (A : Matrix (m c) (m b) ℝ) (B : Matrix (m b) (m a) ℝ) :
    blockAt c b A * blockAt b a B = blockAt c a (A * B) := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · by_cases h : s.1 = c ∧ t.1 = a
    · obtain ⟨s', s⟩ := s
      obtain ⟨t', t⟩ := t
      obtain ⟨rfl, rfl⟩ := h
      simp only [blockAt_apply, Matrix.mul_apply]
    · rw [blockAt_apply_of_ne _ (not_and_or.mp h)]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases not_and_or.mp h with h | h
      · rw [blockAt_apply_of_ne _ (Or.inl h), zero_mul]
      · rw [blockAt_apply_of_ne B (Or.inr h), mul_zero]
  · intro b' _ hb
    exact Finset.sum_eq_zero fun x _ => by rw [blockAt_apply_of_ne A (Or.inr hb), zero_mul]
  · exact fun h => absurd (Finset.mem_univ b) h

theorem blockAt_mul_of_ne {b' : ι} (h : b ≠ b') (A : Matrix (m c) (m b) ℝ)
    (B : Matrix (m b') (m a) ℝ) : blockAt c b A * blockAt b' a B = 0 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.1 = b
  · rw [blockAt_apply_of_ne B (Or.inl (hx ▸ h)), mul_zero]
  · rw [blockAt_apply_of_ne A (Or.inr hx), zero_mul]

end Block

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

section Frames

variable (V : GradedBundle.{v} I M)

/-- The index set of the frames of `V`: the pairs of an index `i` of a bundle and of a vector in the
chosen basis of the model space of `V i`. -/
abbrev FrameIndex : Type v := Σ i : V.Index, Fin (Module.finrank ℝ (V.Model i))

/-- The chosen basis of the model space of `V i`. -/
def modelBasis (i : V.Index) :
    Module.Basis (Fin (Module.finrank ℝ (V.Model i))) ℝ (V.Model i) :=
  Module.finBasis ℝ (V.Model i)

/-- The set of the points `y` at which the trivializations at `y₀` of all bundles of `V` are
defined. -/
def domain (y₀ : M) : Set M :=
  {y | ∀ i, y ∈ (trivializationAt (V.Model i) (V.Fiber i) y₀).baseSet}

theorem isOpen_domain (y₀ : M) : IsOpen (V.domain y₀) := by
  simp only [domain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (trivializationAt (V.Model i) (V.Fiber i) y₀).open_baseSet

theorem mem_domain_self (y : M) : y ∈ V.domain y :=
  fun i => FiberBundle.mem_baseSet_trivializationAt' (F := V.Model i) (E := V.Fiber i) y

/-- The frame of the fibre `V_y` which is given by the trivializations at `y₀`: the vector with the
index `(i, k)` corresponds to the vector `k` in the chosen basis of the model space of `V i`. These
vectors form a basis if `y` lies in the domain of the trivializations at `y₀`, for example for
`y₀ = y`. -/
def frame (y₀ y : M) (s : V.FrameIndex) : V.Fiber s.1 y :=
  (trivializationAt (V.Model s.1) (V.Fiber s.1) y₀).symmL ℝ y (V.modelBasis s.1 s.2)

/-- The coordinates of a vector of the fibre `V_y` in the frame which is given by the
trivializations at `y₀`. -/
def coord (y₀ y : M) (s : V.FrameIndex) : V.Fiber s.1 y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((V.modelBasis s.1).coord s.2)).comp
    ((trivializationAt (V.Model s.1) (V.Fiber s.1) y₀).continuousLinearMapAt ℝ y)

variable {V} {y₀ y : M}

/-- The coordinates of the vectors of the frame. -/
theorem coord_frame (hy : y ∈ V.domain y₀) (i : V.Index)
    (k l : Fin (Module.finrank ℝ (V.Model i))) :
    V.coord y₀ y ⟨i, k⟩ (V.frame y₀ y ⟨i, l⟩) = if k = l then 1 else 0 := by
  change (V.modelBasis i).repr ((trivializationAt (V.Model i) (V.Fiber i) y₀).continuousLinearMapAt
    ℝ y ((trivializationAt (V.Model i) (V.Fiber i) y₀).symmL ℝ y (V.modelBasis i l))) k = _
  rw [Trivialization.continuousLinearMapAt_symmL _ (hy i), Module.Basis.repr_self,
    Finsupp.single_apply]

/-- A vector is the linear combination of the vectors of the frame with its coordinates. -/
theorem sum_coord_smul_frame (hy : y ∈ V.domain y₀) (i : V.Index) (v : V.Fiber i y) :
    ∑ k, V.coord y₀ y ⟨i, k⟩ v • V.frame y₀ y ⟨i, k⟩ = v := by
  change ∑ k, (V.modelBasis i).repr ((trivializationAt (V.Model i) (V.Fiber i) y₀)
    |>.continuousLinearMapAt ℝ y v) k •
      (trivializationAt (V.Model i) (V.Fiber i) y₀).symmL ℝ y (V.modelBasis i k) = v
  simp only [← map_smul, ← map_sum]
  rw [Module.Basis.sum_repr, Trivialization.symmL_continuousLinearMapAt _ (hy i)]

end Frames

section Matrices

variable {V W Z : GradedBundle.{v} I M} {x y z : M}

/-- The matrix of a linear map `V_y → W_z` in the frames which are given by the trivializations of
`V` at `y₀` and of `W` at `z₀`. -/
def matrixAt (y₀ z₀ : M) : V.Hom W y z →ₗ[ℝ] Matrix W.FrameIndex V.FrameIndex ℝ where
  toFun f := Matrix.of fun s t => W.coord z₀ z s (f s.1 t.1 (V.frame y₀ y t))
  map_add' f g := by
    ext s t
    exact map_add (W.coord z₀ z s) _ _
  map_smul' c f := by
    ext s t
    exact map_smul (W.coord z₀ z s) _ _

theorem matrixAt_apply (y₀ z₀ : M) (f : V.Hom W y z) (s : W.FrameIndex) (t : V.FrameIndex) :
    matrixAt y₀ z₀ f s t = W.coord z₀ z s (f s.1 t.1 (V.frame y₀ y t)) := rfl

/-- The matrix of `f` consists of the matrices of its components, when these are written in the
trivializations of the bundles. -/
theorem matrixAt_eq_inCoordinates (y₀ z₀ : M) (f : V.Hom W y z) (s : W.FrameIndex)
    (t : V.FrameIndex) :
    matrixAt y₀ z₀ f s t = (W.modelBasis s.1).repr (ContinuousLinearMap.inCoordinates
      (V.Model t.1) (V.Fiber t.1) (W.Model s.1) (W.Fiber s.1) y₀ y z₀ z (f s.1 t.1)
      (V.modelBasis t.1 t.2)) s.2 := rfl

variable {x₀ y₀ z₀ : M}

/-- The matrix of a composition is the product of the matrices. -/
theorem matrixAt_comp (hy : y ∈ W.domain y₀) (g : W.Hom Z y z) (f : V.Hom W x y) :
    matrixAt x₀ z₀ (comp g f) = matrixAt y₀ z₀ g * matrixAt x₀ y₀ f := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [matrixAt_apply, comp, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← sum_coord_smul_frame hy j (f j t.1 (V.frame x₀ x t))]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The matrix of the identity in one frame is the identity matrix. -/
theorem matrixAt_idHom (hy : y ∈ V.domain y₀) : matrixAt y₀ y₀ (V.idHom y) = 1 := by
  ext ⟨j, k⟩ ⟨i, l⟩
  rw [matrixAt_apply]
  by_cases h : j = i
  · subst h
    simp only [idHom, Pi.single_eq_same, ContinuousLinearMap.id_apply]
    rw [coord_frame hy, Matrix.one_apply]
    simp
  · simp only [idHom, Pi.single_eq_of_ne h, _root_.zero_apply, map_zero]
    rw [Matrix.one_apply_ne]
    exact fun e => h (congrArg Sigma.fst e)

/-- The signs on the components of a linear map are signs on the entries of its matrix. -/
theorem matrixAt_twist (r : ℕ) (f : V.Hom W y z) (s : W.FrameIndex) (t : V.FrameIndex) :
    matrixAt y₀ z₀ (twist r f) s t =
      koszul ((W.degree s.1 - V.degree t.1) * r) • matrixAt y₀ z₀ f s t := by
  simp only [matrixAt_apply, twist, _root_.smul_apply, map_zsmul]

/-- A component of `f` is zero if and only if the entries of the matrix of `f` which belong to this
component are zero. -/
theorem matrixAt_eq_zero_iff (hy : y ∈ V.domain y₀) (hz : z ∈ W.domain z₀) (f : V.Hom W y z)
    (j : W.Index) (i : V.Index) :
    (∀ k l, matrixAt y₀ z₀ f ⟨j, k⟩ ⟨i, l⟩ = 0) ↔ f j i = 0 := by
  constructor
  · intro h
    ext v
    have hl (l) : f j i (V.frame y₀ y ⟨i, l⟩) = 0 := by
      rw [← sum_coord_smul_frame hz j (f j i (V.frame y₀ y ⟨i, l⟩))]
      exact Finset.sum_eq_zero fun k _ => by
        rw [show W.coord z₀ z ⟨j, k⟩ (f j i (V.frame y₀ y ⟨i, l⟩)) = 0 from h k l, zero_smul]
    rw [← sum_coord_smul_frame hy i v]
    simp only [map_sum, map_smul, hl, smul_zero, Finset.sum_const_zero, _root_.zero_apply]
  · intro h k l
    rw [matrixAt_apply, h, _root_.zero_apply, map_zero]

/-- A linear map is determined by its matrix. -/
theorem matrixAt_injective (hy : y ∈ V.domain y₀) (hz : z ∈ W.domain z₀) :
    Function.Injective (matrixAt y₀ z₀ : V.Hom W y z → _) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext j i
  exact (matrixAt_eq_zero_iff hy hz f j i).mp fun k l => by rw [hf, Matrix.zero_apply]

end Matrices

section Family

variable {ι : Type w} (V : ι → GradedBundle.{v} I M)

/-- The index set of the matrices for a family of graded bundles. Its elements are the triples of an
index `a` of the family, of an index `i` of a bundle of `V a`, and of a vector in the chosen basis
of the model space of this bundle. -/
abbrev BlockIndex : Type (max w v) := Σ a, (V a).FrameIndex

/-- The weight of a triple `(a, i, k)` is the degree of the bundle with the index `i` of `V a`. -/
def weight (s : BlockIndex V) : ℤ := (V s.1).degree s.2.1

variable [DecidableEq ι] (a b : ι) {x y z : M}

/-- The matrix of a linear map from a fibre of `V a` to a fibre of `V b`, as the block at the place
`(b, a)` of a matrix for the whole family. The frames are given by the trivializations of `V a` at
`y₀` and of `V b` at `z₀`. -/
def blockMatrix (y₀ z₀ : M) :
    (V a).Hom (V b) y z →ₗ[ℝ] Matrix (BlockIndex V) (BlockIndex V) ℝ :=
  blockAt (m := fun a => (V a).FrameIndex) b a ∘ₗ matrixAt y₀ z₀

variable {V a b} {x₀ y₀ z₀ : M}

theorem blockMatrix_eq (f : (V a).Hom (V b) y z) :
    blockMatrix V a b y₀ z₀ f =
      blockAt (m := fun a => (V a).FrameIndex) b a (matrixAt y₀ z₀ f) := rfl

@[simp] theorem blockMatrix_apply (f : (V a).Hom (V b) y z) (s : (V b).FrameIndex)
    (t : (V a).FrameIndex) :
    blockMatrix V a b y₀ z₀ f ⟨b, s⟩ ⟨a, t⟩ = matrixAt y₀ z₀ f s t :=
  blockAt_apply (m := fun a => (V a).FrameIndex) _ s t

theorem blockMatrix_apply_of_ne (f : (V a).Hom (V b) y z) {s t : BlockIndex V}
    (h : s.1 ≠ b ∨ t.1 ≠ a) : blockMatrix V a b y₀ z₀ f s t = 0 :=
  blockAt_apply_of_ne _ h

theorem blockMatrix_injective (hy : y ∈ (V a).domain y₀) (hz : z ∈ (V b).domain z₀) :
    Function.Injective (blockMatrix V a b y₀ z₀ : (V a).Hom (V b) y z → _) :=
  blockAt_injective.comp (matrixAt_injective hy hz)

/-- The identity of a fibre of `V a` corresponds to the projection to the block of `V a`. -/
theorem blockMatrix_idHom (hy : y ∈ (V a).domain y₀) :
    blockMatrix V a a y₀ y₀ ((V a).idHom y) =
      Matrix.diagonal fun s => if s.1 = a then 1 else 0 := by
  rw [blockMatrix_eq, matrixAt_idHom hy]
  exact blockAt_one

variable [Fintype ι]

/-- The matrix of a composition is the product of the matrices. -/
theorem blockMatrix_comp {c : ι} (hy : y ∈ (V b).domain y₀) (g : (V b).Hom (V c) y z)
    (f : (V a).Hom (V b) x y) :
    blockMatrix V a c x₀ z₀ (comp g f) =
      blockMatrix V b c y₀ z₀ g * blockMatrix V a b x₀ y₀ f := by
  rw [blockMatrix_eq, matrixAt_comp hy]
  exact (blockAt_mul _ _).symm

/-- The ring of matrices for a finite family of graded bundles is graded by the weights. -/
instance : Raw.Coeff (Matrix (BlockIndex V) (BlockIndex V) ℝ) := Raw.matrixCoeff ℝ (weight V)

/-- The signs on the components of a linear map are the signs of the convolution product on its
matrix. -/
theorem blockMatrix_twist (r : ℕ) (f : (V a).Hom (V b) y z) :
    blockMatrix V a b y₀ z₀ (twist r f) = Raw.twist r (blockMatrix V a b y₀ z₀ f) := by
  ext s t
  refine Eq.trans ?_ (Raw.matrix_twist_apply (weight V) r _ s t).symm
  by_cases h : s.1 = b ∧ t.1 = a
  · obtain ⟨s', s⟩ := s
    obtain ⟨t', t⟩ := t
    obtain ⟨rfl, rfl⟩ := h
    rw [blockMatrix_apply, blockMatrix_apply, matrixAt_twist]
    rfl
  · rw [blockMatrix_apply_of_ne _ (not_and_or.mp h), blockMatrix_apply_of_ne _ (not_and_or.mp h),
      smul_zero]

/-- A linear map has internal degree `q` if and only if its matrix has internal degree `q`. -/
theorem blockMatrix_mem_grade_iff (hy : y ∈ (V a).domain y₀) (hz : z ∈ (V b).domain z₀)
    (f : (V a).Hom (V b) y z) (q : ℤ) :
    blockMatrix V a b y₀ z₀ f ∈ Raw.Coeff.grade q ↔ IsHomogeneous f q := by
  change (∀ s t : BlockIndex V, weight V s - weight V t ≠ q → _) ↔ _
  constructor
  · intro h j i hq
    refine (matrixAt_eq_zero_iff hy hz f j i).mp fun k l => ?_
    rw [← blockMatrix_apply]
    exact h ⟨b, j, k⟩ ⟨a, i, l⟩ hq
  · intro h s t hq
    by_cases hst : s.1 = b ∧ t.1 = a
    · obtain ⟨s', j, k⟩ := s
      obtain ⟨t', i, l⟩ := t
      obtain ⟨rfl, rfl⟩ := hst
      rw [blockMatrix_apply]
      exact (matrixAt_eq_zero_iff hy hz f j i).mpr (h j i hq) k l
    · exact blockMatrix_apply_of_ne _ (not_and_or.mp hst)

variable (V) in
/-- The identities of the fibres of all graded bundles of the family give the identity matrix. -/
theorem sum_blockMatrix_idHom (y : M) : ∑ a, blockMatrix V a a y y ((V a).idHom y) = 1 := by
  simp only [blockMatrix_eq, matrixAt_idHom ((V _).mem_domain_self y)]
  exact sum_blockAt_one

end Family

end GradedBundle

namespace BundleCochain

open GradedBundle SmoothSimplicialSet Prism

variable {S T : SmoothSimplicialSet.{u} I M} {ι : Type w} [Fintype ι] [DecidableEq ι]
  (V : ι → GradedBundle.{v} I M)

/-- The matrices of a cochain `α` with values in the linear maps from `V a` to `V b`. The matrix of
`α(σ)` is written in the frames which are given at the last vertex `y` and at the first vertex `z`
of `σ` by the trivializations of `V a` at `y` and of `V b` at `z`. It is the block at the place
`(b, a)` of a matrix for the whole family. -/
def toMatrix (a b : ι) : BundleCochain S (V a) (V b) →+
    Raw.Cochain S.space (Matrix (BlockIndex V) (BlockIndex V) ℝ) where
  toFun α := ⟨fun n σ =>
    blockMatrix V a b (S.vertex (Fin.last n) σ) (S.vertex 0 σ) (α.val n σ)⟩
  map_zero' := by
    ext n σ : 1
    exact map_zero (blockMatrix V a b _ _)
  map_add' α β := by
    ext n σ : 1
    exact map_add (blockMatrix V a b _ _) _ _

variable {V} {a b c : ι}

theorem toMatrix_val (α : BundleCochain S (V a) (V b)) (n : ℕ) (σ : S.space _⦋n⦌) :
    (toMatrix V a b α).val n σ =
      blockMatrix V a b (S.vertex (Fin.last n) σ) (S.vertex 0 σ) (α.val n σ) := rfl

/-- The matrix of a value does not change if the vertices get other names. -/
theorem blockMatrix_app (α : BundleCochain S (V a) (V b)) {n : ℕ}
    (σ : S.space _⦋n⦌) {y z : M} (hy : S.vertex (Fin.last n) σ = y) (hz : S.vertex 0 σ = z) :
    blockMatrix V a b y z (α.app σ hy hz) = (toMatrix V a b α).val n σ := by
  subst hy hz
  rfl

/-- A cochain is determined by its matrices. -/
theorem toMatrix_injective : Function.Injective (toMatrix (S := S) V a b) := by
  intro α β h
  ext n σ : 3
  exact blockMatrix_injective ((V a).mem_domain_self _) ((V b).mem_domain_self _)
    (congrArg (fun x => x.val n σ) h)

section Operations

/-- The matrices of a product are the convolution product of the matrices. -/
theorem toMatrix_conv (α : BundleCochain S (V b) (V c)) (β : BundleCochain S (V a) (V b)) :
    toMatrix V a c (α ⋆ β) = toMatrix V b c α * toMatrix V a b β := by
  ext n σ : 1
  rw [Raw.Cochain.mul_val]
  refine (Raw.map_splits (blockMatrix V a c _ _) _).trans (Raw.splits_congr fun p r h => ?_)
  rw [blockMatrix_comp ((V b).mem_domain_self _), blockMatrix_twist, blockMatrix_app,
    blockMatrix_app]

/-- The matrices of `δα` are the inner-face differential of the matrices of `α`. -/
theorem toMatrix_differential (α : BundleCochain S (V a) (V b)) :
    toMatrix V a b (differential α) = Raw.differential (toMatrix V a b α) := by
  ext n σ : 1
  cases n with
  | zero => exact map_zero (blockMatrix V a b _ _)
  | succ n =>
    refine (map_sum (blockMatrix V a b _ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, blockMatrix_app]

/-- The identity cochain of `V a` corresponds to the projection to the block of `V a` in simplicial
degree zero. -/
theorem toMatrix_one : toMatrix (S := S) V a a 1 =
    ⟨fun n _ => if n = 0 then Matrix.diagonal fun s => if s.1 = a then 1 else 0 else 0⟩ := by
  ext n σ : 1
  cases n with
  | zero => exact blockMatrix_idHom ((V a).mem_domain_self _)
  | succ n => exact map_zero (blockMatrix V a a _ _)

variable (S V) in
/-- The unit of the ring of matrix cochains is the sum of the identity cochains of the graded
bundles of the family. -/
theorem sum_toMatrix_one : ∑ a, toMatrix (S := S) V a a 1 = 1 := by
  ext n σ : 1
  rw [Raw.Cochain.sum_val]
  cases n with
  | zero => exact sum_blockMatrix_idHom V (S.vertex 0 σ)
  | succ n => exact Finset.sum_eq_zero fun a _ => map_zero (blockMatrix V a a _ _)

/-- The matrices of the pull-back of a cochain are the pull-back of its matrices. -/
theorem toMatrix_pullback (f : S.space ⟶ T.space) (hf : ∀ x, T.base (f.app _ x) = S.base x)
    (α : BundleCochain T (V a) (V b)) :
    toMatrix V a b (pullback f hf α) = Raw.pullback _ f (toMatrix V a b α) := by
  ext n σ : 1
  exact blockMatrix_app α _ _ _

end Operations

section Blocks

/-- The product of two blocks which do not fit together is zero. -/
theorem toMatrix_mul_of_ne {b' : ι} (h : b ≠ b') (α : BundleCochain S (V b) (V c))
    (β : BundleCochain S (V a) (V b')) : toMatrix V b c α * toMatrix V a b' β = 0 := by
  ext n σ : 1
  rw [Raw.Cochain.mul_val]
  refine Raw.splits_eq_zero _ fun p r e => ?_
  rw [toMatrix_val, toMatrix_val, ← blockMatrix_twist]
  exact blockAt_mul_of_ne h _ _

variable (x : Raw.Cochain S.space (Matrix (BlockIndex V) (BlockIndex V) ℝ)) (n : ℕ)
  (σ : S.space _⦋n⦌) (s t : BlockIndex V)

/-- Multiplication by the identity cochain of `V b` from the left keeps the rows which belong to
`V b` and replaces the other rows by zero. -/
theorem toMatrix_one_mul_val_apply : (toMatrix V b b 1 * x).val n σ s t =
    if s.1 = b then x.val n σ s t else 0 := by
  have h0 : Matrix.diagonal (fun s : BlockIndex V => if s.1 = b then (1 : ℝ) else 0) ∈
      Raw.Coeff.grade 0 := fun s t hst =>
    Matrix.diagonal_apply_ne _ fun h => hst (h ▸ sub_self _)
  rw [toMatrix_one, Raw.Cochain.mul_val, Raw.splits_eq_single (p := 0) (r := n) (Nat.zero_add n)]
  · simp only [ite_true, Raw.slice_full, Raw.twist_apply n h0, zero_mul, koszul_zero, one_smul]
    rw [Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]
  · intro p r _ hp
    simp only [ite_eq_right hp, map_zero, zero_mul]

/-- Multiplication by the identity cochain of `V a` from the right keeps the columns which belong to
`V a` and replaces the other columns by zero. -/
theorem mul_toMatrix_one_val_apply : (x * toMatrix V a a 1).val n σ s t =
    if t.1 = a then x.val n σ s t else 0 := by
  rw [toMatrix_one, Raw.Cochain.mul_val, Raw.splits_eq_single (p := n) (r := 0) (Nat.add_zero n)]
  · simp only [ite_true, Raw.slice_full, Raw.twist_zero]
    rw [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero]
  · intro p r e hp
    have hr : r ≠ 0 := by omega
    simp only [ite_eq_right hr, mul_zero]

end Blocks

section Conditions

variable {α : BundleCochain S (V a) (V b)}

/-- A cochain has total degree `m` if and only if its matrices have total degree `m`. -/
theorem toMatrix_mem_grade_iff {m : ℤ} :
    toMatrix V a b α ∈ Raw.grade S.space (Matrix (BlockIndex V) (BlockIndex V) ℝ) m ↔
      α ∈ grade S (V a) (V b) m :=
  forall₂_congr fun _ _ =>
    blockMatrix_mem_grade_iff ((V a).mem_domain_self _) ((V b).mem_domain_self _) _ _

/-- A cochain is normalized if and only if its matrices are normalized. -/
theorem toMatrix_mem_normalized_iff :
    toMatrix V a b α ∈ Raw.normalized S.space (Matrix (BlockIndex V) (BlockIndex V) ℝ) ↔
      α ∈ normalized S (V a) (V b) :=
  forall₃_congr fun _ _ _ =>
    map_eq_zero_iff _ (blockMatrix_injective ((V a).mem_domain_self _) ((V b).mem_domain_self _))

end Conditions

end BundleCochain

end GlobalResolutions
