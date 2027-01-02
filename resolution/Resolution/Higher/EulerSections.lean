module

public import Resolution.Higher.LinearFields
public import Resolution.Higher.Slots

/-!
# Euler fields on the graded bundles of free complexes

Let `F` be a finite complex of free modules over an algebra `R`, let `D` be a derivation of `R`, and
let the elements `e_a` of the frames have integer weights `w_a`. The derivation acts on the
sections, the elements of the terms `F₁, F₂, …`: it acts on the coefficients by `D`, and it
multiplies the elements of the frame by their weights (`FreeComplex.eulerSections`). The section `x`
has the weight `d` with respect to `D` if it is an eigenvector of this operator for the eigenvalue
`d` (`FreeComplex.eulerPart`).

The functions on the graded bundle with the sections `F₁, F₂, …` are the multilinear cochains with
values in `R`. Let `ξ^a` be the coordinates of the fibres that are dual to the frame. The linear
vector field

`D̃ = D - ∑ w_a ξ^a ∂_{ξ^a}`

acts on the functions (`FreeComplex.eulerField`, `FreeComplex.eulerField_nary`). It is a derivation
(`FreeComplex.eulerField_cup`). If `D` is the Euler field `∑ y_j ∂_{y_j}` of the smooth functions on
a tube, then `D̃` is the total Euler field of Section 8 of the paper, see
`Resolution/Higher/SmoothEulerField.lean`.

* `FreeComplex.hasWeight_iff_eulerField_comp_coder`: a multilinear operation has the weight `v` if
  and only if the commutator of `D̃` with its vector field is `v` times this vector field.
* `FreeComplex.IsAlgebroid.hasWeight_iff_eulerField_ceD`: let the first matrix of `F` be homogeneous
  and let the derivations of the anchor have the weights of the frame of `F₀`. Then all brackets of
  a structure of an `L∞`-algebroid have weight zero if and only if `[D̃, Q] = 0`, where `Q` is the
  homological vector field of the structure.
* `FreeComplex.hasWeight_zero_iff_eulerField_comp_expo`: the Taylor coefficients of a morphism have
  weight zero if and only if the pullback of functions intertwines the two vector fields.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

namespace FreeComplex

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-! ### The action on the sections -/

/-- The action of a derivation `D` of `R` on the sections of a complex whose frame elements have
integer weights. It acts on the coefficients by `D`, and it multiplies the elements of the frame by
their weights. -/
def eulerSections (F : FreeComplex R) (D : Derivation k R R) (w : ∀ i, Fin (F.rank i) → ℤ) :
    F.Total →ₗ[k] F.Total where
  toFun x i b := D (x i b) + w (i + 1) b • x i b
  map_add' x y := funext fun i ↦ funext fun b ↦ by
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r x := funext fun i ↦ funext fun b ↦ by
    simp only [Pi.smul_apply, Derivation.map_smul, smul_add, RingHom.id_apply, smul_comm r]

variable {F F' : FreeComplex R} {D : Derivation k R R} {w : ∀ i, Fin (F.rank i) → ℤ}
  {w' : ∀ i, Fin (F'.rank i) → ℤ}

theorem eulerSections_apply (x : F.Total) (i : ℕ) (b : Fin (F.rank (i + 1))) :
    F.eulerSections D w x i b = D (x i b) + w (i + 1) b • x i b := rfl

/-- The action on the sections is compatible with the action on the scalars. -/
theorem eulerSections_smul (a : R) (x : F.Total) :
    F.eulerSections D w (a • x) = D a • x + a • F.eulerSections D w x :=
  funext fun i ↦ funext fun b ↦ by
    rw [eulerSections_apply, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, eulerSections_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_smul_comm, mul_comm (x i b)]
    abel

theorem isHomog_eulerSections :
    IsHomog (F.gradedModule k).gr (F.gradedModule k).gr 0 (F.eulerSections D w) :=
  fun n x hx i hi ↦ funext fun b ↦ by
    have h : x i b = 0 := congrFun (hx i (by rwa [add_zero] at hi)) b
    rw [eulerSections_apply, h, map_zero, smul_zero, add_zero]
    rfl

/-- The elements of the frame are eigenvectors, and their weights are the eigenvalues. -/
theorem eulerSections_frameElement (x : Σ i, Fin (F.rank (i + 1))) :
    F.eulerSections D w (F.frameElement x) = w (x.1 + 1) x.2 • F.frameElement x := by
  obtain ⟨i, b⟩ := x
  funext i' b'
  rw [eulerSections_apply, Pi.smul_apply, Pi.smul_apply, frameElement]
  obtain rfl | hi := eq_or_ne i' i
  · rw [Pi.single_eq_same]
    obtain rfl | hb := eq_or_ne b' b
    · rw [Pi.single_eq_same, Derivation.map_one_eq_zero, zero_add]
    · rw [Pi.single_eq_of_ne hb, map_zero, smul_zero, smul_zero, zero_add]
  · rw [Pi.single_eq_of_ne hi, Pi.zero_apply, map_zero, smul_zero, smul_zero, zero_add]

/-- The sections of weight `d` with respect to the derivation `D`: the eigenvectors of the action of
`D` on the sections for the eigenvalue `d`. -/
def eulerPart (F : FreeComplex R) (D : Derivation k R R) (w : ∀ i, Fin (F.rank i) → ℤ) (d : ℤ) :
    Submodule k F.Total where
  carrier := {x | F.eulerSections D w x = d • x}
  add_mem' {x y} hx hy := by
    change F.eulerSections D w (x + y) = d • (x + y)
    rw [map_add, show F.eulerSections D w x = d • x from hx,
      show F.eulerSections D w y = d • y from hy, smul_add]
  zero_mem' := by
    change F.eulerSections D w 0 = d • 0
    rw [map_zero, smul_zero]
  smul_mem' r x hx := by
    change F.eulerSections D w (r • x) = d • r • x
    rw [map_smul, show F.eulerSections D w x = d • x from hx, smul_comm]

theorem mem_eulerPart {d : ℤ} {x : F.Total} :
    x ∈ F.eulerPart D w d ↔ F.eulerSections D w x = d • x := Iff.rfl

/-- A section has the weight `d` if and only if the coefficient of every frame element of weight `w`
is an eigenvector of `D` for the eigenvalue `d - w`. -/
theorem mem_eulerPart_iff {d : ℤ} {x : F.Total} : x ∈ F.eulerPart D w d ↔
    ∀ (i : ℕ) (b : Fin (F.rank (i + 1))), D (x i b) = (d - w (i + 1) b) • x i b := by
  rw [mem_eulerPart, funext_iff]
  refine forall_congr' fun i ↦ funext_iff.trans (forall_congr' fun b ↦ ?_)
  rw [eulerSections_apply, sub_smul, eq_sub_iff_add_eq]
  rfl

/-- The action multiplies the word in the elements of the frame by the sum of their weights. -/
theorem der_eulerSections_prod {n : ℕ} (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    der (F.eulerSections D w) (List.ofFn fun j ↦ ι (F.gradedModule k).gr
        (F.frameElement (x j))).prod =
      (∑ j, w ((x j).1 + 1) (x j).2) •
        (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
      der_ι_mul_of_isHomog_zero isHomog_eulerSections, eulerSections_frameElement, ih, map_zsmul,
      smul_mul_assoc, mul_smul_comm, ← add_smul]

/-- The word in the elements of the frame has the sum of their weights as its weight. -/
theorem prod_frameElement_mem_wordWeight_eulerPart {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod ∈
      wordWeight (F.gradedModule k).gr (F.eulerPart D w) (∑ j, w ((x j).1 + 1) (x j).2) := by
  induction n with
  | zero => simpa using one_mem_wordWeight
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact ι_mul_mem_wordWeight_of_mem (frameElement_mem_gr (x 0))
      (mem_eulerPart.2 (eulerSections_frameElement (x 0))) (ih fun j ↦ x j.succ)

/-! ### The weights of operations -/

/-- The derivation `D` preserves the degree of the scalars, which is zero. -/
private theorem isHomog_derivation :
    IsHomog (Cdga.ofComm k R).gr (Cdga.ofComm k R).gr 0 (D : R →ₗ[k] R) := fun i a ha ↦ by
  rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
  · exact Cdga.mem_ofComm_gr.2 (.inl rfl)
  · rw [map_zero]; exact zero_mem _

private theorem derivation_mul (a b : R) :
    (D : R →ₗ[k] R) (a * b) = (D : R →ₗ[k] R) a * b + a * (D : R →ₗ[k] R) b := by
  refine (D.leibniz a b).trans ?_
  rw [add_comm, smul_eq_mul, smul_eq_mul, mul_comm b]
  rfl

/-- On the words in the elements of the frame the commutator of the action on the sections with an
operation of weight `v` is `v` times the operation. -/
private theorem commutator_nary {v : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (h : HasWeight (F.gradedModule k).gr (F.eulerPart D w) (F'.eulerPart D w') v f) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    nary (F.gradedModule k).gr (F'.eulerSections D w' ∘ₗ f - f ∘ₗ der (F.eulerSections D w))
        (fun j ↦ F.frameElement (x j)) =
      nary (F.gradedModule k).gr (v • f) fun j ↦ F.frameElement (x j) :=
  h.comp_sub_comp_der_apply isHomog_eulerSections (fun _ _ ↦ mem_eulerPart.1)
    (fun _ _ ↦ mem_eulerPart.1) (prod_frameElement_mem_wordWeight_eulerPart x)

private theorem isLin_zsmul {m v : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f) : IsLin (F.gradedModule k) m (v • f) := fun i a ha x c ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf ha, smul_comm v, smul_comm v]

/-- **The weight of an operation as an eigenvalue.** A multilinear operation `f` has the weight `v`
with respect to the derivation `D` if and only if `θ ∘ f - f ∘ θ = v f`, where `θ` is the action of
`D` on the sections and on the words in the sections. -/
theorem hasWeight_iff_eulerSections {m v : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f) :
    HasWeight (F.gradedModule k).gr (F.eulerPart D w) (F'.eulerPart D w') v f ↔
      F'.eulerSections D w' ∘ₗ f - f ∘ₗ der (F.eulerSections D w) = v • f :=
  ⟨fun h ↦ hom_ext_frame (isLin_comp_sub_comp_der isHomog_derivation isHomog_eulerSections
      eulerSections_smul eulerSections_smul hf) (isLin_zsmul hf) fun _ x ↦ commutator_nary h x,
    fun h ↦ .of_comp_sub_comp_der h isHomog_eulerSections (fun _ _ ↦ mem_eulerPart.1)
      fun _ _ ↦ mem_eulerPart.2⟩

/-! ### The vector field on the graded bundle -/

/-- **The linear vector field** `D̃ = D - ∑ w_a ξ^a ∂_{ξ^a}` on the graded bundle with the sections
`F₁, F₂, …`, as an operator on the functions, the multilinear cochains with values in `R`; the
operator is defined on all linear maps. Here `D` is a derivation of `R`, `ξ^a` are the coordinates
of the fibres that are dual to the frame, and `w_a` are the weights of the frame
(`FreeComplex.eulerField_nary`). -/
abbrev eulerField (F : FreeComplex R) (D : Derivation k R R) (w : ∀ i, Fin (F.rank i) → ℤ) :
    (GSym (F.gradedModule k).gr →ₗ[k] R) →ₗ[k] GSym (F.gradedModule k).gr →ₗ[k] R :=
  linearField (F.gradedModule k).gr (D : R →ₗ[k] R) (F.eulerSections D w)

/-- **The vector field in coordinates.** A multilinear function `φ` is a sum of terms
`f ξ^{b₁} ⋯ ξ^{bₙ}`, where the coefficients `f` are given by its values on the elements of the
frame. The coefficients of `D̃ φ` are `D f - (w_{b₁} + ⋯ + w_{bₙ}) f`. -/
theorem eulerField_nary (φ : GSym (F.gradedModule k).gr →ₗ[k] R) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    nary (F.gradedModule k).gr (F.eulerField D w φ) (fun j ↦ F.frameElement (x j)) =
      D (nary (F.gradedModule k).gr φ fun j ↦ F.frameElement (x j)) -
        (∑ j, w ((x j).1 + 1) (x j).2) •
          nary (F.gradedModule k).gr φ fun j ↦ F.frameElement (x j) := by
  rw [nary, nary, linearField_apply, der_eulerSections_prod, map_zsmul]
  rfl

/-- On the functions of the base the vector field is the derivation `D`. -/
theorem eulerField_constCochain (a : R) :
    F.eulerField D w (constCochain (F.gradedModule k).gr a) =
      constCochain (F.gradedModule k).gr (D a) :=
  linearField_constCochain a

/-- The vector field is a derivation of degree zero of the algebra of functions. -/
theorem eulerField_cup (m : ℤ) (φ ψ : GSym (F.gradedModule k).gr →ₗ[k] R) :
    F.eulerField D w (cup m φ ψ) =
      cup m (F.eulerField D w φ) ψ + cup m φ (F.eulerField D w ψ) :=
  linearField_cup isHomog_eulerSections derivation_mul m φ ψ

/-- The vector field maps homogeneous multilinear functions of degree `n` to such functions. -/
theorem isLin_eulerField {n : ℤ} {φ : GSym (F.gradedModule k).gr →ₗ[k] R}
    (hφ : IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k R).gr n φ)
    (hφ' : IsLin (F.gradedModule k) n φ) :
    IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k R).gr n (F.eulerField D w φ) ∧
      IsLin (F.gradedModule k) n (F.eulerField D w φ) :=
  ⟨isHomog_linearField isHomog_eulerSections isHomog_derivation hφ,
    isLin_linearField isHomog_derivation isHomog_eulerSections derivation_mul eulerSections_smul
      hφ'⟩

/-! ### The commutators with operations, structures and morphisms -/

/-- **Weights of operations and the vector field.** Composition with the coderivation of an
operation `f` is, up to a sign, the vertical vector field with the components `f` on the graded
bundle. A multilinear operation has the weight `v` if and only if the commutator of `D̃` with this
vector field is `v` times the vector field. -/
theorem hasWeight_iff_eulerField_comp_coder {m v : ℤ}
    {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr m f)
    (hf' : IsLin (F.gradedModule k) m f) :
    HasWeight (F.gradedModule k).gr (F.eulerPart D w) (F.eulerPart D w) v f ↔
      ∀ (n : ℤ) (φ : GSym (F.gradedModule k).gr →ₗ[k] R),
        IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k R).gr n φ → IsLin (F.gradedModule k) n φ →
        F.eulerField D w (φ ∘ₗ GSym.coder f) - F.eulerField D w φ ∘ₗ GSym.coder f =
          v • (φ ∘ₗ GSym.coder f) := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (F.gradedModule k) (b := -1)
    fun i hi ↦ F.degreePart_eq_bot_of_nonneg k (by lia)
  exact (hasWeight_iff_eulerSections hf').trans
    (linearField_comp_coder_iff isHomog_eulerSections 𝓑 hf).symm

section Structures

variable {δ : Fin (F.rank 0) → Derivation k R R} {s : LInfAlgebroid (F.gradedModule k)}

/-- If the first matrix of the complex is homogeneous, then it commutes with the actions of the
derivation. -/
private theorem mulVec_eulerSections
    (hd : ∀ a b, D (F.d 0 a b) = (w 1 b - w 0 a) • F.d 0 a b) (x : F.Total) (a : Fin (F.rank 0)) :
    (F.d 0 *ᵥ F.eulerSections D w x 0) a =
      D ((F.d 0 *ᵥ x 0) a) + w 0 a • (F.d 0 *ᵥ x 0) a := by
  change ∑ b, F.d 0 a b * (D (x 0 b) + w 1 b • x 0 b) =
    D (∑ b, F.d 0 a b * x 0 b) + w 0 a • ∑ b, F.d 0 a b * x 0 b
  rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Derivation.leibniz, hd, smul_eq_mul, smul_eq_mul, mul_add, mul_smul_comm, mul_smul_comm,
    mul_comm (x 0 b), sub_smul]
  abel

/-- The commutator of `D` with the anchor of a section `x` is the anchor of the section that is
given by the action of `D` on `x`. -/
private theorem derivation_anchor (hd : ∀ a b, D (F.d 0 a b) = (w 1 b - w 0 a) • F.d 0 a b)
    (hδ : ∀ a f, D (δ a f) = δ a (D f) + w 0 a • δ a f) (x : F.Total) (f : R) :
    D (F.anchor δ x f) = F.anchor δ (F.eulerSections D w x) f + F.anchor δ x (D f) := by
  have value (y : F.Total) (g : R) : F.anchor δ y g = ∑ a, (F.d 0 *ᵥ y 0) a * δ a g := by
    rw [anchor_apply, _root_.sum_apply]
    rfl
  rw [value, value, value, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulVec_eulerSections hd, Derivation.leibniz, hδ, smul_eq_mul, smul_eq_mul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_comm (δ a f)]
  abel

/-- Let the first matrix of the complex be homogeneous, and let the derivations of the anchor have
the weights of the frame of `F₀`. Then the vector field `D̃` commutes with the homological vector
field of a structure on the functions of the base. -/
theorem IsAlgebroid.eulerField_comp_Q (hs : F.IsAlgebroid δ s)
    (hd : ∀ a b, D (F.d 0 a b) = (w 1 b - w 0 a) • F.d 0 a b)
    (hδ : ∀ a f, D (δ a f) = δ a (D f) + w 0 a • δ a f) :
    F.eulerField D w ∘ₗ s.Q = s.Q ∘ₗ (D : R →ₗ[k] R) := by
  have value (f : R) (c : GSym (F.gradedModule k).gr) : s.Q f c = F.anchor δ (letter _ c) f := by
    rw [(F.strictAnchor s.toPreLInfAlgebroid).Q_apply, hs.Q_ι,
      show (Cdga.ofComm k R).d f = 0 from rfl, smul_zero, zero_add]
  refine LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linearField_apply, value, value, value, der,
    letter_coder, sub_eq_iff_eq_add']
  exact derivation_anchor hd hδ _ f

/-- **A structure has weight zero if and only if `[D̃, Q] = 0`.** Let the first matrix of the
complex be homogeneous, and let the derivations of the anchor have the weights of the frame of `F₀`.
Let `s` be a structure of an `L∞`-algebroid on `F` with the given differential and anchor. All
brackets of `s` have weight zero if and only if `D̃` commutes with the homological vector field of
`s`, which is the Chevalley–Eilenberg differential of the functions on the graded bundle. -/
theorem IsAlgebroid.hasWeight_iff_eulerField_ceD (hs : F.IsAlgebroid δ s)
    (hd : ∀ a b, D (F.d 0 a b) = (w 1 b - w 0 a) • F.d 0 a b)
    (hδ : ∀ a f, D (δ a f) = δ a (D f) + w 0 a • δ a f) :
    HasWeight (F.gradedModule k).gr (F.eulerPart D w) (F.eulerPart D w) 0 s.q ↔
      ∀ (n : ℤ) (φ : GSym (F.gradedModule k).gr →ₗ[k] R),
        IsHomog (gr (F.gradedModule k).gr) (Cdga.ofComm k R).gr n φ → IsLin (F.gradedModule k) n φ →
        F.eulerField D w (s.ceD n φ) = s.ceD n (F.eulerField D w φ) := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (F.gradedModule k) (b := -1)
    fun i hi ↦ F.degreePart_eq_bot_of_nonneg k (by lia)
  have hQ := hs.eulerField_comp_Q hd hδ
  rw [commute_linearField_ceD_iff isHomog_eulerSections 𝓑, and_iff_left hQ, ← sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ .of_comp_sub_comp_der (h.trans (zero_smul ℤ _).symm)
    isHomog_eulerSections (fun _ _ ↦ mem_eulerPart.1) fun _ _ ↦ mem_eulerPart.2⟩
  refine hom_ext_frame (isLin_linearField_q isHomog_derivation isHomog_eulerSections
    eulerSections_smul s.toPreLInfAlgebroid hQ) (fun i a ha x c ↦ by simp) fun n x ↦ ?_
  refine (commutator_nary h x).trans ?_
  rw [zero_smul]

/-- **Morphisms of weight zero and the vector fields.** Let the ground ring contain `ℚ`. The Taylor
coefficients of an `L∞`-morphism have weight zero if and only if the pullback of functions along the
morphism intertwines the vector fields of the two graded bundles. -/
theorem hasWeight_zero_iff_eulerField_comp_expo [Algebra ℚ k]
    {s : PreLInfAlgebroid (F.gradedModule k)} {t : PreLInfAlgebroid (F'.gradedModule k)}
    (Φ : LInfHom s t) :
    HasWeight (F.gradedModule k).gr (F.eulerPart D w) (F'.eulerPart D w') 0 Φ.F ↔
      ∀ (n : ℤ) (φ : GSym (F'.gradedModule k).gr →ₗ[k] R),
        IsHomog (gr (F'.gradedModule k).gr) (Cdga.ofComm k R).gr n φ →
        IsLin (F'.gradedModule k) n φ →
        F.eulerField D w (φ ∘ₗ GSym.expo Φ.F) = F'.eulerField D w' φ ∘ₗ GSym.expo Φ.F := by
  obtain ⟨𝓑, -⟩ := exists_dualBasis_of_projective (F'.gradedModule k) (b := -1)
    fun i hi ↦ F'.degreePart_eq_bot_of_nonneg k (by lia)
  rw [linearField_comp_expo_iff isHomog_eulerSections 𝓑 Φ.isHomog_F Φ.F_one,
    hasWeight_iff_eulerSections Φ.isLin_F, zero_smul, sub_eq_zero]

end Structures

end FreeComplex

end Resolution
