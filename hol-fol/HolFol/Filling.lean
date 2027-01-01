module

public import HolFol.Extension
public import HolFol.Adapted
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Lifting of structures and morphisms along homomorphisms of the parameters

Let `φ i : 𝓑 → 𝓑' i` be a family of homomorphisms of dg algebras over a field of characteristic
zero, such as the restrictions of the polynomial forms on a simplex to its faces. Suppose that a
structure over each `𝓑' i` is given, and that they are compatible: for every tuple in `𝓑 ⊗ 𝓦` there
is one element of `𝓑 ⊗ 𝓦` whose image in `𝓑' i ⊗ 𝓦` is, for all `i`, the bracket of the images of
the tuple. Then there is a structure over `𝓑` which induces all of them
(`HolFol.StructOver.exists_lift`), and the same holds for morphisms (`HolFol.HomOver.exists_lift`).

These theorems need the hypotheses of the transfer theorem and of the lifting theorem: the map `p`
from `𝓦` to the target, for morphisms the map `p'` from `𝓦'` to the target, is surjective with a
kernel which is acyclic for a finite filtration, `𝓦` is graded projective with generators in degrees
which are bounded above, and `𝓐` has no nonzero elements of negative degree. The degrees of `𝓑` are
nonnegative and bounded. Both statements follow from the transfer theorem and from the lifting
theorem for morphisms over the algebra `𝓑 ⊗ 𝓐`. For structures these are applied to the quotient of
`𝓑 ⊗ 𝓦` by the elements which all maps `φ i ⊗ 1` and `1 ⊗ p` send to zero, and for morphisms to the
same quotient of the target `𝓑 ⊗ 𝓦'`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section Words

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
variable {𝒳 : ℤ → Submodule k X} {𝒴 : ℤ → Submodule k Y} {𝒵 : ℤ → Submodule k Z}

/-- The maps of words which are induced by linear maps are compatible with compositions. -/
theorem GSym.map_map_of_eq [Decomposition 𝒳] {f : X →ₗ[k] Y} (hf : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i)
    {g : Y →ₗ[k] Z} (hg : ∀ i, ∀ y ∈ 𝒴 i, g y ∈ 𝒵 i) {h : X →ₗ[k] Z}
    (hh : ∀ i, ∀ x ∈ 𝒳 i, h x ∈ 𝒵 i) (e : ∀ x, g (f x) = h x) (c : GSym 𝒳) :
    GSym.map g hg (GSym.map f hf c) = GSym.map h hh c := by
  refine LinearMap.congr_fun (f := (GSym.map g hg).toLinearMap ∘ₗ (GSym.map f hf).toLinearMap)
    (g := (GSym.map h hh).toLinearMap) (hom_ext (by simp) fun i x _ c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
  rw [map_mul, map_mul, map_mul, map_ι, map_ι, map_ι, hc, e]

/-- A linear map which is surjective in every degree induces a surjective map of words. -/
theorem GSym.map_surjective_of_gr [Decomposition 𝒴] {f : X →ₗ[k] Y}
    (hf : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i) (hs : ∀ i, ∀ y ∈ 𝒴 i, ∃ x ∈ 𝒳 i, f x = y) :
    Function.Surjective (GSym.map f hf) := by
  intro c
  induction c using GSym.induction with
  | one => exact ⟨1, map_one _⟩
  | add c c' h h' =>
    obtain ⟨z, rfl⟩ := h
    obtain ⟨z', rfl⟩ := h'
    exact ⟨z + z', map_add _ _ _⟩
  | smul r c h =>
    obtain ⟨z, rfl⟩ := h
    exact ⟨r • z, map_smul _ _ _⟩
  | mul i y hy c h =>
    obtain ⟨z, rfl⟩ := h
    obtain ⟨x, -, rfl⟩ := hs i y hy
    exact ⟨ι 𝒳 x * z, by rw [map_mul, map_ι]⟩

/-- An element whose images under jointly injective maps of degree zero are homogeneous is
homogeneous. -/
theorem mem_gr_of_projections [Decomposition 𝒳] [Decomposition 𝒴] {I : Type*} {N : I → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] {𝒩 : ∀ i, ℤ → Submodule k (N i)}
    [∀ i, Decomposition (𝒩 i)] {pr₀ : X →ₗ[k] Y} (h₀ : ∀ i, ∀ x ∈ 𝒳 i, pr₀ x ∈ 𝒴 i)
    {pr : ∀ i, X →ₗ[k] N i} (h : ∀ i, ∀ j, ∀ x ∈ 𝒳 j, pr i x ∈ 𝒩 i j)
    (hinj : ∀ x, pr₀ x = 0 → (∀ i, pr i x = 0) → x = 0) {n : ℤ} {x : X} (hx₀ : pr₀ x ∈ 𝒴 n)
    (hx : ∀ i, pr i x ∈ 𝒩 i n) : x ∈ 𝒳 n := by
  have e : x - decompose 𝒳 x n = 0 := by
    refine hinj _ ?_ fun i ↦ ?_
    · rw [map_sub, map_decompose_of_homog h₀, decompose_of_mem_same _ hx₀, sub_self]
    · rw [map_sub, map_decompose_of_homog (h i), decompose_of_mem_same _ (hx i), sub_self]
  rw [sub_eq_zero.1 e]
  exact (decompose 𝒳 x n).2

/-- A linear map is determined by its compositions with jointly injective maps, and it exists if its
values exist. -/
theorem exists_hom_of_projections {I : Type*} {N : I → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] {pr₀ : X →ₗ[k] Y} {pr : ∀ i, X →ₗ[k] N i}
    (hinj : ∀ x, pr₀ x = 0 → (∀ i, pr i x = 0) → x = 0) {g₀ : Z →ₗ[k] Y} {g : ∀ i, Z →ₗ[k] N i}
    (hg : ∀ c, ∃ x, pr₀ x = g₀ c ∧ ∀ i, pr i x = g i c) :
    ∃ q : Z →ₗ[k] X, (∀ c, pr₀ (q c) = g₀ c) ∧ ∀ i c, pr i (q c) = g i c := by
  choose q hq₀ hq using hg
  refine ⟨⟨⟨q, fun c c' ↦ ?_⟩, fun r c ↦ ?_⟩, hq₀, fun i c ↦ hq c i⟩
  · refine sub_eq_zero.1 (hinj _ ?_ fun i ↦ ?_)
    · rw [map_sub, map_add, hq₀, hq₀, hq₀, map_add, sub_self]
    · rw [map_sub, map_add, hq, hq, hq, map_add, sub_self]
  · refine sub_eq_zero.1 (hinj _ ?_ fun i ↦ ?_)
    · rw [map_sub, RingHom.id_apply, map_smul, hq₀, hq₀, map_smul, sub_self]
    · rw [map_sub, RingHom.id_apply, map_smul, hq, hq, map_smul, sub_self]

/-- The images of the homogeneous parts under a surjective linear map are a decomposition of the
target if the kernel contains the homogeneous components of its elements. -/
@[reducible]
noncomputable def decompositionMap (𝒳 : ℤ → Submodule k X) [Decomposition 𝒳] {f : X →ₗ[k] Y}
    (hf : Function.Surjective f) (hf' : ∀ x, f x = 0 → ∀ i, f (decompose 𝒳 x i) = 0) :
    Decomposition fun i ↦ (𝒳 i).map f :=
  let r : ∀ i, 𝒳 i →ₗ[k] (𝒳 i).map f := fun i ↦
    (f ∘ₗ (𝒳 i).subtype).codRestrict _ fun x ↦ ⟨x, x.2, rfl⟩
  let D : X →ₗ[k] ⨁ i, (𝒳 i).map f := DirectSum.lmap r ∘ₗ (decomposeLinearEquiv 𝒳).toLinearMap
  have hD : ∀ x i, ((D x i : (𝒳 i).map f) : Y) = f (decompose 𝒳 x i) := fun x i ↦ rfl
  have hD₁ : ∀ x x', f x = f x' → D x = D x' := fun x x' h ↦ by
    refine sub_eq_zero.1 ((map_sub D x x').symm.trans (DFinsupp.ext fun i ↦ Subtype.ext ?_))
    exact (hD _ i).trans (hf' _ (by rw [map_sub, h, sub_self]) i)
  have hD₂ : ∀ i x (hx : x ∈ 𝒳 i), D x = lof k ℤ (fun i ↦ (𝒳 i).map f) i ⟨f x, x, hx, rfl⟩ :=
    fun i x hx ↦ by
      simp only [D, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
      rw [decompose_of_mem 𝒳 hx, ← lof_eq_of k, DirectSum.lmap_lof]
      rfl
  have hD₃ : ∀ x, DirectSum.coeLinearMap (fun i ↦ (𝒳 i).map f) (D x) = f x := fun x ↦ by
    refine LinearMap.congr_fun (f := DirectSum.coeLinearMap (fun i ↦ (𝒳 i).map f) ∘ₗ D) (g := f)
      (hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦ ?_) x
    rw [LinearMap.comp_apply, hD₂ i x hx, DirectSum.coeLinearMap_lof]
  have hD₄ : ∀ z, ∃ x, D x = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero D⟩
    | of i y =>
      obtain ⟨_, x, hx, rfl⟩ := y
      exact ⟨x, hD₂ i x hx⟩
    | add z z' h h' =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      exact ⟨x + x', map_add D _ _⟩
  { decompose' := fun y ↦ D (Function.surjInv hf y)
    left_inv := fun y ↦ (hD₃ _).trans (Function.surjInv_eq hf y)
    right_inv := fun z ↦ by
      obtain ⟨x, rfl⟩ := hD₄ z
      exact hD₁ _ _ ((Function.surjInv_eq hf _).trans (hD₃ x)) }

end Words

section Quotient

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- The images of the homogeneous parts of a graded module are a decomposition of the quotient by a
submodule which contains the homogeneous components of its elements. -/
@[reducible]
noncomputable def GrModule.quotDecomposition (𝓦 : GrModule 𝓐 W) (U : Submodule A W)
    (hU : ∀ x ∈ U, ∀ i, (decompose 𝓦.gr x i : W) ∈ U) :
    Decomposition fun i ↦ (𝓦.gr i).map (U.mkQ.restrictScalars k) :=
  decompositionMap 𝓦.gr (f := U.mkQ.restrictScalars k) U.mkQ_surjective fun x hx i ↦
    (Submodule.Quotient.mk_eq_zero U).2 (hU x ((Submodule.Quotient.mk_eq_zero U).1 hx) i)

/-- The quotient of a graded module by a submodule which contains the homogeneous components of its
elements. -/
noncomputable def GrModule.quot (𝓦 : GrModule 𝓐 W) (U : Submodule A W)
    (hU : ∀ x ∈ U, ∀ i, (decompose 𝓦.gr x i : W) ∈ U) : GrModule 𝓐 (W ⧸ U) where
  gr i := (𝓦.gr i).map (U.mkQ.restrictScalars k)
  decomposition := 𝓦.quotDecomposition U hU
  smul_mem := by
    rintro i j a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, 𝓦.smul_mem ha hx, rfl⟩

theorem GrModule.mkQ_mem_quot (𝓦 : GrModule 𝓐 W) (U : Submodule A W)
    (hU : ∀ x ∈ U, ∀ i, (decompose 𝓦.gr x i : W) ∈ U) (i : ℤ) (x : W) (hx : x ∈ 𝓦.gr i) :
    U.mkQ x ∈ (𝓦.quot U hU).gr i := ⟨x, hx, rfl⟩

theorem GrModule.exists_of_mem_quot (𝓦 : GrModule 𝓐 W) (U : Submodule A W)
    (hU : ∀ x ∈ U, ∀ i, (decompose 𝓦.gr x i : W) ∈ U) (i : ℤ) (y : W ⧸ U)
    (hy : y ∈ (𝓦.quot U hU).gr i) : ∃ x ∈ 𝓦.gr i, U.mkQ x = y := hy

/-- **`L∞`-algebroids from projections.** Let `q` be a map with the degree of the sum of the
brackets on a graded module `𝓢`. Suppose that `pr₀` is a map to an `L∞`-algebroid over `𝓐` and that
`pr i` are maps to `L∞`-algebroids over dg algebras `𝓐' i`, which commute with `q` and with the
anchors and which are jointly injective. Then `q` gives an `L∞`-algebroid with the anchor of the
first target. -/
theorem LInfAlgebroid.exists_of_projections {S : Type*} [AddCommGroup S] [Module k S] [Module A S]
    [IsScalarTower k A S] {𝓢 : GrModule 𝓐 S} {q : GSym 𝓢.gr →ₗ[k] S}
    (hq : IsHomog (GSym.gr 𝓢.gr) 𝓢.gr 1 q) (hq1 : q 1 = 0)
    {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] {𝓜 : GrModule 𝓐 M}
    (ℓ : LInfAlgebroid 𝓜) (pr₀ : S →ₗ[A] M)
    (h₀ : ∀ i, ∀ x ∈ 𝓢.gr i, pr₀.restrictScalars k x ∈ 𝓜.gr i)
    (hq₀ : ∀ c, pr₀ (q c) = ℓ.q (GSym.map (pr₀.restrictScalars k) h₀ c))
    {I : Type*} {A' : I → Type*} [∀ i, Ring (A' i)] [∀ i, Algebra k (A' i)]
    {𝓐' : ∀ i, Cdga k (A' i)} (ψ : ∀ i, CdgaHom 𝓐 (𝓐' i)) {N : I → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, Module (A' i) (N i)]
    {𝓝 : ∀ i, GrModule (𝓐' i) (N i)}
    (t : ∀ i, LInfAlgebroid (𝓝 i)) (pr : ∀ i, S →ₗ[k] N i)
    (h : ∀ i, ∀ j, ∀ x ∈ 𝓢.gr j, pr i x ∈ (𝓝 i).gr j)
    (hsmul : ∀ i a x, pr i (a • x) = (ψ i).toAlgHom a • pr i x)
    (hpr : ∀ i c, pr i (q c) = (t i).q (GSym.map (pr i) (h i) c))
    (hprQ : ∀ i a c, (ψ i).toAlgHom (ℓ.Q a (GSym.map (pr₀.restrictScalars k) h₀ c)) =
      (t i).Q ((ψ i).toAlgHom a) (GSym.map (pr i) (h i) c))
    (hinj : ∀ x, pr₀ x = 0 → (∀ i, pr i x = 0) → x = 0) :
    ∃ s : LInfAlgebroid 𝓢, s.q = q ∧
      ∀ a c, s.Q a c = ℓ.Q a (GSym.map (pr₀.restrictScalars k) h₀ c) := by
  have hinj' : ∀ {x y : S}, pr₀ x = pr₀ y → (∀ i, pr i x = pr i y) → x = y := fun {x y} e e' ↦
    sub_eq_zero.1 (hinj _ (by rw [map_sub, e, sub_self]) fun i ↦ by rw [map_sub, e' i, sub_self])
  let P : GSym 𝓢.gr →ₐ[k] GSym 𝓜.gr := GSym.map (pr₀.restrictScalars k) h₀
  have hPι : ∀ x c, P (ι 𝓢.gr x * c) = ι 𝓜.gr (pr₀ x) * P c := fun x c ↦ by
    rw [map_mul]
    exact congrArg (· * P c) (map_ι _ h₀ x)
  have hPsg : ∀ m c, P (sg (GSym.gr 𝓢.gr) m c) = sg (GSym.gr 𝓜.gr) m (P c) := map_sg _ h₀
  have hPgr : ∀ {i c}, c ∈ GSym.gr 𝓢.gr i → P c ∈ GSym.gr 𝓜.gr i := fun hc ↦ map_mem_wt _ h₀ _ hc
  let R : ∀ i, GSym 𝓢.gr →ₐ[k] GSym (𝓝 i).gr := fun i ↦ GSym.map (pr i) (h i)
  have hRι : ∀ i x c, R i (ι 𝓢.gr x * c) = ι (𝓝 i).gr (pr i x) * R i c := fun i x c ↦ by
    rw [map_mul]
    exact congrArg (· * R i c) (map_ι _ (h i) x)
  have hRsg : ∀ i m c, R i (sg (GSym.gr 𝓢.gr) m c) = sg (GSym.gr (𝓝 i).gr) m (R i c) :=
    fun i ↦ map_sg _ (h i)
  let Q : A →ₗ[k] GSym 𝓢.gr →ₗ[k] A := ℓ.Q.compl₂ P.toLinearMap
  have hQP : ∀ a c, Q a c = ℓ.Q a (P c) := fun _ _ ↦ rfl
  refine ⟨{ q := q
            Q := Q
            isHomog_q := hq
            q_one := hq1
            isHomog_Q := fun ha l c hc ↦ ℓ.isHomog_Q ha l _ (hPgr hc)
            Q_one := fun a ↦ by rw [hQP, map_one, ℓ.Q_one]
            Q_mul := fun ha hb c ↦ ℓ.Q_mul ha hb _
            isLin_Q := fun hb i a ha x c ↦ by
              rw [hQP, hQP, hPι, hPι, map_smul]
              exact ℓ.isLin_Q hb ha _ _
            leibniz := ?_
            Q_Q := ?_
            jacobi := ?_ }, rfl, hQP⟩
  · intro i j a x ha hx c
    refine hinj' ?_ fun l ↦ ?_
    · have e₁ : pr₀ (i.negOnePow • a • q (ι 𝓢.gr x * c)) =
          i.negOnePow • a • pr₀ (q (ι 𝓢.gr x * c)) := by
        rw [← LinearMap.coe_restrictScalars k pr₀, map_units_smul, LinearMap.coe_restrictScalars,
          pr₀.map_smul]
      rw [map_add, e₁, pr₀.map_smul, hq₀, hq₀]
      change ℓ.q (P (ι 𝓢.gr (a • x) * c)) = i.negOnePow • a • ℓ.q (P (ι 𝓢.gr x * c)) +
        ℓ.Q a (P (sg (GSym.gr 𝓢.gr) j c)) • pr₀ x
      rw [hPι, hPι, hPsg, pr₀.map_smul]
      exact ℓ.leibniz ha (h₀ j x hx) _
    · have e : pr l (Q a (sg (GSym.gr 𝓢.gr) j c) • x) =
          (t l).Q ((ψ l).toAlgHom a) (R l (sg (GSym.gr 𝓢.gr) j c)) • pr l x := by
        rw [hsmul]
        exact congrArg (· • pr l x) (hprQ l a _)
      rw [hpr, map_add, map_units_smul, hsmul, hpr, e]
      change (t l).q (R l (ι 𝓢.gr (a • x) * c)) =
        i.negOnePow • (ψ l).toAlgHom a • (t l).q (R l (ι 𝓢.gr x * c)) + _
      rw [hRι, hRι, hRsg, hsmul]
      exact (t l).leibniz ((ψ l).map_mem ha) (h l j x hx) _
  · intro i a ha c
    have h1 : ins (Q a) Q c = ins (ℓ.Q a) ℓ.Q (P c) :=
      ins_map _ h₀ .id .id (fun _ ↦ rfl) (fun _ _ ↦ rfl) c
    have h2 : P (coder q c) = coder ℓ.q (P c) := map_coder _ h₀ hq₀ c
    rw [h1, hQP, h2]
    exact ℓ.Q_Q ha _
  · intro c
    refine hinj _ ?_ fun i ↦ ?_
    · rw [hq₀, map_coder _ h₀ hq₀, ℓ.jacobi]
    · rw [hpr, map_coder _ (h i) (hpr i), (t i).jacobi]

end Quotient

section Expansion

variable {k M X ν : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup X] [Module k X]

/-- Elements `e n` of a module `M` and linear forms `c n` on `M` are a *dual basis* of `M` if for
every `m` only finitely many of the coordinates `c n m` are different from zero, and
`m = ∑ n, c n m • e n`. The elements `e n` need not be linearly independent. By the dual basis
lemma, a module has a dual basis if and only if it is projective. The structure `HolFol.DualBasis`
is a version for graded modules, which contains also the degrees of the elements. -/
def IsDualBasis (e : ν → M) (c : ν → Module.Dual k M) : Prop :=
  ∀ m, ∃ x : ν →₀ k, (∀ n, x n = c n m) ∧ Finsupp.linearCombination k e x = m

/-- A basis and its coordinates are a dual basis. -/
theorem isDualBasis_coord (β : Module.Basis ν k M) : IsDualBasis β β.coord :=
  fun m ↦ ⟨β.repr m, fun _ ↦ rfl, β.linearCombination_repr m⟩

/-- **The expansion of the elements of a tensor product.** Let `e n` and `c n` be a dual basis of
`M`. Let `z` be an element of `M ⊗ X`, and let `z n` be its image under the map
`m ⊗ x ↦ c n m • x`. Then only finitely many `z n` are different from zero, and
`z = ∑ n, e n ⊗ z n`. -/
theorem IsDualBasis.exists_sum_tmul {e : ν → M} {c : ν → Module.Dual k M} (h : IsDualBasis e c)
    (z : M ⊗[k] X) : ∃ x : ν →₀ X,
      (∀ n, x n = TensorProduct.lift (LinearMap.lsmul k X ∘ₗ c n) z) ∧
        (x.sum fun n y ↦ e n ⊗ₜ[k] y) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul m x =>
    obtain ⟨y, hy, hm⟩ := h m
    refine ⟨y.mapRange (· • x) (zero_smul k x), fun n ↦ congrArg (· • x) (hy n), ?_⟩
    rw [Finsupp.sum_mapRange_index fun n ↦ TensorProduct.tmul_zero X (e n)]
    conv_rhs => rw [← hm, Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun n _ ↦ (TensorProduct.smul_tmul (y n) (e n) x).symm
  | add z z' hz hz' =>
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨x', hx', rfl⟩ := hz'
    exact ⟨x + x', fun n ↦ by rw [_root_.add_apply, hx, hx', map_add],
      Finsupp.sum_add_index' (fun n ↦ TensorProduct.tmul_zero X (e n))
        fun n ↦ TensorProduct.tmul_add (e n)⟩

end Expansion

section Evaluation

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- A linear form on `𝓑` which vanishes on the homogeneous elements whose degree is not `j`. -/
def OnDeg (𝓑 : Cdga k B) (j : ℤ) (l : Module.Dual k B) : Prop :=
  ∀ i, i ≠ j → ∀ b ∈ 𝓑.gr i, l b = 0

theorem OnDeg.eq_zero {j : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) (hj : 𝓑.gr j = ⊥) :
    l = 0 :=
  hom_ext_of_mem (𝒲 := 𝓑.gr) fun i b hb ↦ by
    by_cases hi : i = j
    · subst hi
      rw [hj, Submodule.mem_bot] at hb
      rw [hb, map_zero, map_zero]
    · rw [hl i hi b hb, LinearMap.zero_apply]

theorem OnDeg.comp_d {j : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) :
    OnDeg 𝓑 (j - 1) (l ∘ₗ 𝓑.d) := fun i hi _ hb ↦ hl (i + 1) (by omega) _ (𝓑.d_mem hb)

theorem OnDeg.comp_mul {j : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) {i : ℤ} {a : B}
    (ha : a ∈ 𝓑.gr i) (n : ℤ) :
    OnDeg 𝓑 (j - i) (l ∘ₗ LinearMap.mulLeft k a ∘ₗ sg 𝓑.gr n) := fun i' hi b hb ↦
  hl (i + i') (by omega) _ (SetLike.mul_mem_graded ha (sg_mem hb n))

/-- The map `b ⊗ x ↦ l b • x` for a linear form `l` on `𝓑`. -/
noncomputable def evL {𝓦 : GrModule 𝓐 W} (l : Module.Dual k B) : TMod 𝓑 𝓦 →ₗ[k] W :=
  (TensorProduct.lift (LinearMap.lsmul k W ∘ₗ l) : B ⊗[k] W →ₗ[k] W)

/-- The map `b ⊗ x ↦ l x • b` for a linear form `l` on `𝓦`. -/
noncomputable def evR {𝓦 : GrModule 𝓐 W} (l : Module.Dual k W) : TMod 𝓑 𝓦 →ₗ[k] B :=
  (TensorProduct.lift ((LinearMap.lsmul k B ∘ₗ l).flip) : B ⊗[k] W →ₗ[k] B)

variable {𝓦 : GrModule 𝓐 W}

omit [IsScalarTower k A W] in
theorem evL_tmk (l : Module.Dual k B) (b : B) (x : W) : evL l (tmk 𝓑 𝓦 b x) = l b • x := rfl

omit [IsScalarTower k A W] in
theorem evR_tmk (l : Module.Dual k W) (b : B) (x : W) : evR l (tmk 𝓑 𝓦 b x) = l x • b := rfl

omit [IsScalarTower k A W] in
/-- Linear maps on `𝓑 ⊗ 𝓦` agree if they agree on all products `b ⊗ x`. -/
theorem tmk_ext_all {X : Type*} [AddCommGroup X] [Module k X] {f g : TMod 𝓑 𝓦 →ₗ[k] X}
    (h : ∀ b x, f (tmk 𝓑 𝓦 b x) = g (tmk 𝓑 𝓦 b x)) : f = g :=
  TensorProduct.ext' (R := k) (M := B) (N := W) h

theorem evL_lmap {𝓜 : GrModule 𝓐 M} (l : Module.Dual k B) (p : W →ₗ[A] M) (x : TMod 𝓑 𝓦) :
    evL l (lmap 𝓑 (𝓜 := 𝓜) p x) = p (evL l x) :=
  LinearMap.congr_fun (f := evL l ∘ₗ (lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k)
    (g := p.restrictScalars k ∘ₗ evL l) (tmk_ext_all fun b x ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, lmap_tmk, evL_tmk,
        LinearMap.comp_apply, evL_tmk, map_smul, LinearMap.restrictScalars_apply]) x

omit [IsScalarTower k A W] in
theorem evR_bmap {B' : Type*} [Ring B'] [Algebra k B'] {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑')
    (l : Module.Dual k W) (x : TMod 𝓑 𝓦) : evR l (bmap 𝓦 φ x) = φ.toAlgHom (evR l x) :=
  LinearMap.congr_fun (f := evR l ∘ₗ bmap 𝓦 φ) (g := φ.toAlgHom.toLinearMap ∘ₗ evR l)
    (tmk_ext_all fun b x ↦ by
      rw [LinearMap.comp_apply, bmap_tmk, evR_tmk, LinearMap.comp_apply, evR_tmk, map_smul,
        AlgHom.toLinearMap_apply]) x

theorem evL_mem {m j : ℤ} {x : TMod 𝓑 𝓦} (hx : x ∈ (𝓦.tensor 𝓑).gr m) {l : Module.Dual k B}
    (hl : OnDeg 𝓑 j l) : evL l x ∈ 𝓦.gr (m - j) := by
  change x ∈ Submodule.span k _ at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem x h =>
    obtain ⟨i, i', rfl, b, hb, w, hw, rfl⟩ := h
    rw [evL_tmk]
    by_cases hi : i = j
    · subst hi
      rw [add_sub_cancel_left]
      exact Submodule.smul_mem _ _ hw
    · rw [hl i hi b hb, zero_smul]
      exact zero_mem _

theorem evL_d (𝓦 : DGModule 𝓐 W) {j : ℤ} {l : Module.Dual k B} (hl : OnDeg 𝓑 j l)
    (x : TMod 𝓑 𝓦.toGrModule) :
    evL l ((𝓦.tensor 𝓑).d x) = evL (l ∘ₗ 𝓑.d) x + j.negOnePow • 𝓦.d (evL l x) :=
  LinearMap.congr_fun (f := evL l ∘ₗ (𝓦.tensor 𝓑).d)
    (g := evL (l ∘ₗ 𝓑.d) + j.negOnePow • (𝓦.d ∘ₗ evL l)) (tmk_ext fun i i' b hb x _ ↦ by
      rw [LinearMap.comp_apply, tensor_d_tmk 𝓦 hb, map_add, map_units_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, evL_tmk, evL_tmk, evL_tmk, evL_tmk, map_smul,
        LinearMap.comp_apply]
      by_cases hi : i = j
      · rw [hi]
      · rw [hl i hi b hb, zero_smul, smul_zero, smul_zero]) x

theorem evL_smul {i' : ℤ} (b : B) {a : A} (ha : a ∈ 𝓐.gr i') (l : Module.Dual k B)
    (x : TMod 𝓑 𝓦) :
    evL l (tm 𝓑 𝓐 b a • x) = a • evL (l ∘ₗ LinearMap.mulLeft k b ∘ₗ sg 𝓑.gr i') x :=
  LinearMap.congr_fun (f := evL l ∘ₗ Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b a))
    (g := Algebra.lsmul k k W a ∘ₗ evL (l ∘ₗ LinearMap.mulLeft k b ∘ₗ sg 𝓑.gr i'))
    (tmk_ext fun j j' b' hb' x _ ↦ by
      rw [LinearMap.comp_apply, Algebra.lsmul_apply, tm_smul_tmk ha hb', map_units_smul, evL_tmk,
        LinearMap.comp_apply, evL_tmk, Algebra.lsmul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, sg_apply hb', map_units_smul, map_units_smul, smul_comm a,
        LinearMap.mulLeft_apply]
      rcases Int.units_eq_one_or (i' * j).negOnePow with h | h <;>
        simp only [h, one_smul, Units.neg_smul, neg_smul]) x

end Evaluation

section DualBasis

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} (𝓑 : Cdga k B)
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {𝓦 : GrModule 𝓐 W} (𝓔 : DualBasis 𝓦)

/-- The coordinates `b ⊗ x ↦ b ⊗ coord x` of `𝓑 ⊗ 𝓦`, as a linear map over `k`. -/
noncomputable def DualBasis.tensorCoord : TMod 𝓑 𝓦 →ₗ[k] 𝓔.I →₀ TAlg 𝓑 𝓐 :=
  (TensorProduct.lift (LinearMap.mk₂ k
    (fun (b : B) (x : W) ↦ Finsupp.mapRange.linearMap (tm 𝓑 𝓐 b) (𝓔.coord x))
    (fun b b' x ↦ by ext i; simp) (fun r b x ↦ by ext i; simp)
    (fun b x x' ↦ by rw [map_add, map_add])
    (fun r b x ↦ by
      rw [← LinearMap.coe_restrictScalars k 𝓔.coord, map_smul, map_smul])) :
    B ⊗[k] W →ₗ[k] 𝓔.I →₀ TAlg 𝓑 𝓐)

theorem DualBasis.tensorCoord_tmk (b : B) (x : W) : 𝓔.tensorCoord 𝓑 (tmk 𝓑 𝓦 b x) =
    Finsupp.mapRange.linearMap (tm 𝓑 𝓐 b) (𝓔.coord x) := rfl

theorem DualBasis.tensorCoord_smul (a : TAlg 𝓑 𝓐) (y : TMod 𝓑 𝓦) :
    𝓔.tensorCoord 𝓑 (a • y) = a • 𝓔.tensorCoord 𝓑 y := by
  refine LinearMap.congr_fun (f := 𝓔.tensorCoord 𝓑 ∘ₗ
      (LinearMap.toSpanSingleton (TAlg 𝓑 𝓐) (TMod 𝓑 𝓦) y).restrictScalars k)
    (g := (LinearMap.toSpanSingleton (TAlg 𝓑 𝓐) (𝓔.I →₀ TAlg 𝓑 𝓐)
      (𝓔.tensorCoord 𝓑 y)).restrictScalars k) (tm_ext fun i i' b _ a ha ↦ ?_) a
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
  refine LinearMap.congr_fun (f := 𝓔.tensorCoord 𝓑 ∘ₗ Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b a))
    (g := Algebra.lsmul k k (𝓔.I →₀ TAlg 𝓑 𝓐) (tm 𝓑 𝓐 b a) ∘ₗ 𝓔.tensorCoord 𝓑)
    (tmk_ext fun j j' b' hb' x _ ↦ ?_) y
  rw [LinearMap.comp_apply, Algebra.lsmul_apply, tm_smul_tmk ha hb', map_units_smul,
    LinearMap.comp_apply, Algebra.lsmul_apply, tensorCoord_tmk, tensorCoord_tmk, map_smul]
  ext ν
  change (i' * j).negOnePow • tm 𝓑 𝓐 (b * b') (a * 𝓔.coord x ν) =
    tm 𝓑 𝓐 b a * tm 𝓑 𝓐 b' (𝓔.coord x ν)
  rw [tm_mul_tm ha hb']

/-- The dual basis `1 ⊗ e i` of `𝓑 ⊗ 𝓦`, with the same index set and the same degrees. -/
noncomputable def DualBasis.tensor : DualBasis (𝓦.tensor 𝓑) where
  I := 𝓔.I
  e i := tmk 𝓑 𝓦 1 (𝓔.e i)
  deg := 𝓔.deg
  coord := { 𝓔.tensorCoord 𝓑 with map_smul' := 𝓔.tensorCoord_smul 𝓑 }
  e_mem i := tmk_one_mem (𝓔.e_mem i)
  coord_mem := fun {j y} hy i ↦ by
    change 𝓔.tensorCoord 𝓑 y i ∈ _
    change y ∈ Submodule.span k _ at hy
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | mem x h =>
      obtain ⟨n, n', rfl, b, hb, w, hw, rfl⟩ := h
      rw [tensorCoord_tmk, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, add_sub_assoc]
      exact tm_mem hb (𝓔.coord_mem hw i)
  sum_coord y := by
    change Finsupp.linearCombination (TAlg 𝓑 𝓐) (fun i ↦ tmk 𝓑 𝓦 1 (𝓔.e i))
      (𝓔.tensorCoord 𝓑 y) = y
    refine LinearMap.congr_fun (f := (Finsupp.linearCombination (TAlg 𝓑 𝓐)
      (fun i ↦ tmk 𝓑 𝓦 1 (𝓔.e i))).restrictScalars k ∘ₗ 𝓔.tensorCoord 𝓑) (g := LinearMap.id)
      (tmk_ext fun n n' b _ x hx ↦ ?_) y
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, tensorCoord_tmk,
      Finsupp.linearCombination_apply, Finsupp.mapRange.linearMap_apply, LinearMap.id_apply]
    refine (Finsupp.sum_mapRange_index (g := 𝓔.coord x)
      (h := fun (i : 𝓔.I) (a : TAlg 𝓑 𝓐) ↦ a • tmk 𝓑 𝓦 1 (𝓔.e i))
      fun i ↦ zero_smul (TAlg 𝓑 𝓐) (tmk 𝓑 𝓦 1 (𝓔.e i))).trans ?_
    conv_rhs => rw [← 𝓔.sum_coord x, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [tm_smul_tmk (𝓔.coord_mem hx i) (SetLike.one_mem_graded 𝓑.gr), mul_zero,
      Int.negOnePow_zero, one_smul, mul_one]

end DualBasis

section Field

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable {I : Type*} {B' : I → Type*} [∀ i, Ring (B' i)] [∀ i, Algebra k (B' i)]
  {𝓑' : ∀ i, Cdga k (B' i)}

/-- An element of `𝓑 ⊗ 𝓜` which is zero over all `𝓑' i` lifts to an element of `𝓑 ⊗ 𝓦` with the same
property. -/
theorem exists_lmap_eq_of_bmap_eq_zero {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M}
    (hp : Function.Surjective p) (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) {x : TMod 𝓑 𝓜}
    (hx : ∀ i, bmap 𝓜 (φ i) x = 0) :
    ∃ y : TMod 𝓑 𝓦, lmap 𝓑 p y = x ∧ ∀ i, bmap 𝓦 (φ i) y = 0 := by
  obtain ⟨σ, hσ⟩ := (p.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hp)
  have hσ' : ∀ x, p (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
  let S : TMod 𝓑 𝓜 →ₗ[k] TMod 𝓑 𝓦 := (LinearMap.lTensor B σ : B ⊗[k] M →ₗ[k] B ⊗[k] W)
  have hS : ∀ b x, S (tmk 𝓑 𝓜 b x) = tmk 𝓑 𝓦 b (σ x) := fun _ _ ↦ rfl
  refine ⟨S x, ?_, fun i ↦ ?_⟩
  · refine LinearMap.congr_fun (f := (lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k ∘ₗ S)
      (g := LinearMap.id) (tmk_ext_all fun b x ↦ ?_) x
    rw [LinearMap.comp_apply, hS, LinearMap.restrictScalars_apply, lmap_tmk, hσ',
      LinearMap.id_apply]
  · let S' : TMod (𝓑' i) 𝓜 →ₗ[k] TMod (𝓑' i) 𝓦 :=
      (LinearMap.lTensor (B' i) σ : B' i ⊗[k] M →ₗ[k] B' i ⊗[k] W)
    have h : bmap 𝓦 (φ i) ∘ₗ S = S' ∘ₗ bmap 𝓜 (φ i) := tmk_ext_all fun b x ↦ rfl
    have h' := LinearMap.congr_fun h x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at h'
    exact h'

universe u in
/-- A graded-commutative dg algebra over a field has a basis of homogeneous elements, and the
coordinates of `b` with respect to this basis are those of the homogeneous components of `b`. -/
theorem Cdga.exists_basis {B : Type u} [Ring B] [Algebra k B] (𝓑 : Cdga k B) :
    ∃ (ν : Type u) (β : Module.Basis ν k B) (deg : ν → ℤ), (∀ n, β n ∈ 𝓑.gr (deg n)) ∧
      ∀ n, OnDeg 𝓑 (deg n) (β.coord n) := by
  have h := Decomposition.isInternal 𝓑.gr
  let v := fun i ↦ Module.Basis.ofVectorSpace k (𝓑.gr i)
  refine ⟨Σ i, Module.Basis.ofVectorSpaceIndex k (𝓑.gr i), h.collectedBasis v, Sigma.fst,
    fun n ↦ ?_, ?_⟩
  · rw [h.collectedBasis_coe v]
    exact (v n.1 n.2).2
  · rintro ⟨j, n⟩ i hi b hb
    exact h.collectedBasis_repr_of_mem_ne v hi hb

omit [IsScalarTower k A W] in
/-- The expansion of an element of `𝓑 ⊗ 𝓦` with respect to a basis of `𝓑`. -/
theorem exists_sum_tmk {ν : Type*} (β : Module.Basis ν k B) {𝓦 : GrModule 𝓐 W} (x : TMod 𝓑 𝓦) :
    ∃ s : Finset ν, x = ∑ n ∈ s, tmk 𝓑 𝓦 (β n) (evL (β.coord n) x) :=
  let ⟨y, hy, h⟩ := (isDualBasis_coord β).exists_sum_tmul (X := W) x
  ⟨y.support, h.symm.trans (Finset.sum_congr rfl fun n _ ↦ congrArg (tmk 𝓑 𝓦 (β n)) (hy n))⟩

omit [IsScalarTower k A W] in
/-- An element of `𝓑 ⊗ 𝓦` is zero if all linear forms on the homogeneous parts of `𝓑` map it to
zero. -/
theorem eq_zero_of_evL {𝓦 : GrModule 𝓐 W} {x : TMod 𝓑 𝓦}
    (h : ∀ j l, OnDeg 𝓑 j l → evL l x = 0) : x = 0 := by
  obtain ⟨ν, β, deg, -, hβ⟩ := 𝓑.exists_basis
  obtain ⟨s, hs⟩ := exists_sum_tmk β x
  rw [hs]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [h _ _ (hβ n), map_zero]

omit [IsScalarTower k A W] in
/-- An element of `𝓑 ⊗ 𝓦` is zero if all linear forms on `𝓦` map it to zero. -/
theorem eq_zero_of_evR {𝓦 : GrModule 𝓐 W} {x : TMod 𝓑 𝓦} (h : ∀ l, evR l x = 0) : x = 0 := by
  classical
  let β := Module.Basis.ofVectorSpace k W
  let E := (TensorProduct.equivFinsuppOfBasisRight β : B ⊗[k] W ≃ₗ[k] _ →₀ B)
  have hE : ∀ (x : TMod 𝓑 𝓦) n, E x n = evR (β.coord n) x := fun x n ↦
    (TensorProduct.equivFinsuppOfBasisRight_apply β (M := B) x n).trans (LinearMap.congr_fun
      (f := (TensorProduct.rid k B).toLinearMap ∘ₗ LinearMap.lTensor B (β.coord n))
      (g := evR (𝓑 := 𝓑) (𝓦 := 𝓦) (β.coord n)) (TensorProduct.ext' fun b w ↦ rfl) x)
  have h' : E x = 0 := Finsupp.ext fun n ↦ (hE x n).trans (h _)
  exact E.map_eq_zero_iff.1 h'

/-- A graded subspace is the image of a projection of degree zero. -/
theorem exists_gradedProj {X : Type*} [AddCommGroup X] [Module k X] (𝒳 : ℤ → Submodule k X)
    [Decomposition 𝒳] (J : Submodule k X) (hJ : ∀ x ∈ J, ∀ i, (decompose 𝒳 x i : X) ∈ J) :
    ∃ π : X →ₗ[k] X, (∀ i, ∀ x ∈ 𝒳 i, π x ∈ 𝒳 i) ∧ (∀ x, π x ∈ J) ∧ ∀ x ∈ J, π x = x := by
  classical
  have h : ∀ i, ∃ ρ : X →ₗ[k] X, (∀ x, ρ x ∈ J ⊓ 𝒳 i) ∧ ∀ x ∈ J ⊓ 𝒳 i, ρ x = x := fun i ↦ by
    obtain ⟨g, hg⟩ := (J ⊓ 𝒳 i).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    exact ⟨(J ⊓ 𝒳 i).subtype ∘ₗ g, fun x ↦ (g x).2, fun x hx ↦
      congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)⟩
  choose ρ hρ hρ' using h
  let π : X →ₗ[k] X := DirectSum.toModule k ℤ X (fun i ↦ ρ i ∘ₗ (𝒳 i).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒳).toLinearMap
  have hπ : ∀ i, ∀ x ∈ 𝒳 i, π x = ρ i x := fun i x hx ↦ by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
    rw [decompose_of_mem 𝒳 hx, ← lof_eq_of k, toModule_lof]
    rfl
  refine ⟨π, fun i x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hπ i x hx]
    exact (hρ i x).2
  · induction x using Decomposition.inductionOn 𝒳 with
    | zero => rw [map_zero]; exact zero_mem _
    | homogeneous x => rw [hπ _ _ x.2]; exact (hρ _ _).1
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · conv_lhs => rw [← DirectSum.sum_support_decompose 𝒳 x]
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝒳 x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hπ i _ (decompose 𝒳 x i).2, hρ' i _ ⟨hJ x hx i, (decompose 𝒳 x i).2⟩]

section TensorKernel

variable {𝓦 : DGModule 𝓐 W} (𝓜 : GrModule 𝓐 M) (p : W →ₗ[A] M) (𝓝 : FilModule 𝓐 W)
  (φ : ∀ i, CdgaHom 𝓑 (𝓑' i))

variable (𝓦) in
/-- The homogeneous elements of `𝓑 ⊗ ker p` which are zero over all `𝓑' i`. -/
noncomputable def relGr (m : ℤ) : Submodule k (TMod 𝓑 𝓦.toGrModule) :=
  (𝓦.tensor 𝓑).gr m ⊓ (LinearMap.ker ((lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k) ⊓
    ⨅ i, LinearMap.ker (bmap 𝓦.toGrModule (φ i)))

theorem mem_relGr {m : ℤ} {x : TMod 𝓑 𝓦.toGrModule} : x ∈ relGr 𝓦 𝓜 p φ m ↔
    x ∈ (𝓦.tensor 𝓑).gr m ∧ lmap 𝓑 (𝓜 := 𝓜) p x = 0 ∧ ∀ i, bmap 𝓦.toGrModule (φ i) x = 0 := by
  simp only [relGr, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.restrictScalars_apply]

variable (𝓑 𝓦) in
/-- The filtration of `𝓑 ⊗ 𝓦` which combines a filtration of `𝓦` with the degree in `𝓑`. It is the
sum of the products `𝓑 ^ j ⊗ fil (q - j)`. -/
noncomputable def tensorFil (q : ℕ) : Submodule k (TMod 𝓑 𝓦.toGrModule) where
  carrier := {x | ∀ j l, OnDeg 𝓑 j l → evL l x ∈ 𝓝.fil (q - j.toNat)}
  add_mem' h h' j l hl := by rw [map_add]; exact add_mem (h j l hl) (h' j l hl)
  zero_mem' j l _ := by rw [map_zero]; exact zero_mem _
  smul_mem' r x h j l hl := by rw [map_smul]; exact Submodule.smul_mem _ r (h j l hl)

variable {𝓜 p 𝓝 φ}

omit [IsScalarTower k A W] in
theorem FilModule.fil_anti (𝓝 : FilModule 𝓐 W) {q q' : ℕ} (h : q ≤ q') : 𝓝.fil q' ≤ 𝓝.fil q :=
  antitone_nat_of_succ_le 𝓝.fil_succ_le h

theorem evL_mem_of_relGr (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) {m j : ℤ} {x : TMod 𝓑 𝓦.toGrModule}
    (hx : x ∈ relGr 𝓦 𝓜 p φ m) {l : Module.Dual k B} (hl : OnDeg 𝓑 j l) :
    evL l x ∈ 𝓝.gr (m - j) := by
  obtain ⟨h₁, h₂, -⟩ := (mem_relGr 𝓜 p φ).1 hx
  exact h𝓝.mem_gr.2 ⟨evL_mem h₁ hl, by rw [← evL_lmap (𝓜 := 𝓜), h₂, map_zero]⟩

theorem tensorFil_smul_aux (h𝓑 : 𝓑.IsNonneg) {i i' : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) {a : A}
    (ha : a ∈ 𝓐.gr i') {q : ℕ} {x : TMod 𝓑 𝓦.toGrModule} (hx : x ∈ tensorFil 𝓑 𝓦 𝓝 q) :
    tm 𝓑 𝓐 b a • x ∈ tensorFil 𝓑 𝓦 𝓝 q ∧
      (0 < i + i' → tm 𝓑 𝓐 b a • x ∈ tensorFil 𝓑 𝓦 𝓝 (q + 1)) := by
  have key : ∀ j l, OnDeg 𝓑 j l → evL l (tm 𝓑 𝓐 b a • x) = 0 ∨
      (0 ≤ i ∧ i ≤ j ∧ ∃ y ∈ 𝓝.fil (q - (j - i).toNat), evL l (tm 𝓑 𝓐 b a • x) = a • y) := by
    intro j l hl
    rw [evL_smul b ha]
    have hl' := hl.comp_mul hb i'
    rcases lt_or_ge (j - i) 0 with h | h
    · refine Or.inl ?_
      rw [hl'.eq_zero (h𝓑 _ h)]
      have h0 : evL (𝓑 := 𝓑) (𝓦 := 𝓦.toGrModule) (0 : Module.Dual k B) = 0 :=
        tmk_ext_all fun b w ↦ by rw [evL_tmk, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]
      rw [h0, LinearMap.zero_apply, smul_zero]
    rcases lt_or_ge i 0 with h' | h'
    · refine Or.inl ?_
      rw [h𝓑 _ h', Submodule.mem_bot] at hb
      have h0 : l ∘ₗ LinearMap.mulLeft k b ∘ₗ sg 𝓑.gr i' = 0 :=
        LinearMap.ext fun c ↦ by simp [hb]
      have h0' : evL (𝓑 := 𝓑) (𝓦 := 𝓦.toGrModule) (0 : Module.Dual k B) = 0 :=
        tmk_ext_all fun b w ↦ by rw [evL_tmk, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]
      rw [h0, h0', LinearMap.zero_apply, smul_zero]
    · exact Or.inr ⟨h', by omega, _, hx _ _ hl', rfl⟩
  refine ⟨fun j l hl ↦ ?_, fun hi j l hl ↦ ?_⟩
  · rcases key j l hl with h | ⟨h₁, h₂, y, hy, h⟩
    · rw [h]; exact zero_mem _
    · rw [h]
      exact 𝓝.fil_anti (by omega) (𝓝.smul_fil ha hy)
  · rcases key j l hl with h | ⟨h₁, h₂, y, hy, h⟩
    · rw [h]; exact zero_mem _
    · rw [h]
      rcases lt_or_ge 0 i' with h' | h'
      · exact 𝓝.fil_anti (by omega) (𝓝.smul_fil_succ h' ha hy)
      · exact 𝓝.fil_anti (by omega) (𝓝.smul_fil ha hy)

theorem d_mem_relGr (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) {m : ℤ} {x : TMod 𝓑 𝓦.toGrModule}
    (hx : x ∈ relGr 𝓦 𝓜 p φ m) : (𝓦.tensor 𝓑).d x ∈ relGr 𝓦 𝓜 p φ (m + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := (mem_relGr 𝓜 p φ).1 hx
  refine (mem_relGr 𝓜 p φ).2 ⟨(𝓦.tensor 𝓑).d_mem h₁, eq_zero_of_evL fun j l hl ↦ ?_, fun i ↦ ?_⟩
  · have h := 𝓝.d_gr (evL_mem_of_relGr h𝓝 hx hl)
    rw [h𝓝.d_eq] at h
    rw [evL_lmap, evL_d 𝓦 hl, map_add, (h𝓝.mem_gr.1 (evL_mem_of_relGr h𝓝 hx hl.comp_d)).2,
      ← LinearMap.coe_restrictScalars k p, map_units_smul, LinearMap.coe_restrictScalars,
      (h𝓝.mem_gr.1 h).2, smul_zero, add_zero]
  · rw [bmap_d, h₃, map_zero]

theorem d_mem_tensorFil (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) {m : ℤ} {q : ℕ}
    {x : TMod 𝓑 𝓦.toGrModule} (hx : x ∈ relGr 𝓦 𝓜 p φ m) (hq : x ∈ tensorFil 𝓑 𝓦 𝓝 q) :
    (𝓦.tensor 𝓑).d x ∈ tensorFil 𝓑 𝓦 𝓝 q := fun j l hl ↦ by
  rw [evL_d 𝓦 hl, ← h𝓝.d_eq]
  exact add_mem (𝓝.fil_anti (by omega) (hq _ _ hl.comp_d)) (units_smul_mem _ _
    (𝓝.d_fil (evL_mem_of_relGr h𝓝 hx hl) (hq _ _ hl)))

variable (𝓜) in
/-- The relative kernel is acyclic for the combined filtration. -/
theorem tensorFil_acyclic (h𝓑 : 𝓑.IsNonneg) (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) {m : ℤ} {q : ℕ} {x : TMod 𝓑 𝓦.toGrModule}
    (hx : x ∈ relGr 𝓦 𝓜 p φ m) (hq : x ∈ tensorFil 𝓑 𝓦 𝓝 q)
    (hdx : (𝓦.tensor 𝓑).d x ∈ tensorFil 𝓑 𝓦 𝓝 (q + 1)) :
    ∃ y ∈ relGr 𝓦 𝓜 p φ (m - 1), y ∈ tensorFil 𝓑 𝓦 𝓝 q ∧
      x - (𝓦.tensor 𝓑).d y ∈ tensorFil 𝓑 𝓦 𝓝 (q + 1) := by
  have ev0 : ∀ x : TMod 𝓑 𝓦.toGrModule, evL (0 : Module.Dual k B) x = 0 :=
    LinearMap.congr_fun (g := 0) (tmk_ext_all fun b w ↦ by
      rw [evL_tmk, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply])
  -- the terms which contain the differential of `𝓑` lie one step deeper
  have hd𝓑 : ∀ {j l} {z : TMod 𝓑 𝓦.toGrModule}, OnDeg 𝓑 j l → z ∈ tensorFil 𝓑 𝓦 𝓝 q →
      evL (l ∘ₗ 𝓑.d) z ∈ 𝓝.fil (q + 1 - j.toNat) := fun {j l z} hl hz ↦ by
    rcases lt_or_ge (j - 1) 0 with h | h
    · rw [hl.comp_d.eq_zero (h𝓑 _ h), ev0]
      exact zero_mem _
    · exact 𝓝.fil_anti (by omega) (hz _ _ hl.comp_d)
  obtain ⟨ν, β, deg, hβ, hβ'⟩ := 𝓑.exists_basis
  -- the projection to the common kernel of all `φ i`
  let J : Submodule k B := ⨅ i, LinearMap.ker (φ i).toAlgHom.toLinearMap
  have memJ : ∀ b, b ∈ J ↔ ∀ i, (φ i).toAlgHom b = 0 := fun b ↦ by
    simp only [J, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  obtain ⟨π, hπ₁, hπ₂, hπ₃⟩ := exists_gradedProj 𝓑.gr J fun b hb j ↦ (memJ _).2 fun i ↦ by
    have h := map_decompose_of_homog (𝒳 := 𝓑.gr) (𝒴 := (𝓑' i).gr)
      (f := (φ i).toAlgHom.toLinearMap) (fun _ _ h ↦ (φ i).map_mem h) b j
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, (memJ b).1 hb i, decompose_zero] at h
    exact h
  -- the coefficients of `x` and their primitives
  have hy : ∀ n, ∃ y ∈ 𝓝.gr (m - deg n - 1), y ∈ 𝓝.fil (q - (deg n).toNat) ∧
      evL (β.coord n) x - 𝓝.d y ∈ 𝓝.fil (q + 1 - (deg n).toNat) := fun n ↦ by
    by_cases hn : (deg n).toNat ≤ q
    · have hdn := hdx _ _ (hβ' n)
      rw [evL_d 𝓦 (hβ' n), ← h𝓝.d_eq] at hdn
      have h := units_smul_mem _ (deg n).negOnePow (sub_mem hdn (hd𝓑 (hβ' n) hq))
      rw [add_sub_cancel_left, negOnePow_smul_smul, negOnePow_congr (b := 0) (by
        rw [sub_zero]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul] at h
      have e : q + 1 - (deg n).toNat = q - (deg n).toNat + 1 := by omega
      rw [e] at h ⊢
      exact h𝓝.acyclic (evL_mem_of_relGr h𝓝 hx (hβ' n)) (hq _ _ (hβ' n)) h
    · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      exact 𝓝.fil_anti (by omega) (hq _ _ (hβ' n))
  choose y hy₁ hy₂ hy₃ using hy
  obtain ⟨s, hs⟩ := exists_sum_tmk β x
  have hxπ : ∀ l, evL l x = ∑ n ∈ s, l (π (β n)) • evL (β.coord n) x := by
    let PW : TMod 𝓑 𝓦.toGrModule →ₗ[k] TMod 𝓑 𝓦.toGrModule :=
      (LinearMap.rTensor W π : B ⊗[k] W →ₗ[k] B ⊗[k] W)
    have hPW : ∀ b w, PW (tmk 𝓑 _ b w) = tmk 𝓑 _ (π b) w := fun _ _ ↦ rfl
    have hPWx : PW x = x := sub_eq_zero.1 (eq_zero_of_evR fun μ ↦ by
      have h : evR μ ∘ₗ PW = π ∘ₗ evR (𝓑 := 𝓑) (𝓦 := 𝓦.toGrModule) μ := tmk_ext_all fun b w ↦ by
        rw [LinearMap.comp_apply, hPW, evR_tmk, LinearMap.comp_apply, evR_tmk, map_smul]
      have h' : evR μ x ∈ J := (memJ _).2 fun i ↦ by
        rw [← evR_bmap, ((mem_relGr 𝓜 p φ).1 hx).2.2 i, map_zero]
      rw [map_sub, ← LinearMap.comp_apply, h, LinearMap.comp_apply, hπ₃ _ h', sub_self])
    intro l
    conv_lhs => rw [← hPWx, hs]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hPW, evL_tmk]
  let Y : TMod 𝓑 𝓦.toGrModule := ∑ n ∈ s, (deg n).negOnePow • tmk 𝓑 _ (π (β n)) (y n)
  have hY : ∀ l, evL l Y = ∑ n ∈ s, (deg n).negOnePow • l (π (β n)) • y n := fun l ↦ by
    simp only [Y, map_sum, map_units_smul, evL_tmk]
  have hYq : Y ∈ tensorFil 𝓑 𝓦 𝓝 q := fun j l hl ↦ by
    rw [hY]
    refine sum_mem fun n _ ↦ units_smul_mem _ _ ?_
    by_cases hj : deg n = j
    · rw [← hj]
      exact Submodule.smul_mem _ _ (hy₂ n)
    · rw [hl _ hj _ (hπ₁ _ _ (hβ n)), zero_smul]
      exact zero_mem _
  refine ⟨Y, (mem_relGr 𝓜 p φ).2 ⟨?_, ?_, fun i ↦ ?_⟩, hYq, fun j l hl ↦ ?_⟩
  · refine sum_mem fun n _ ↦ units_smul_mem _ _ ?_
    have h := tmk_mem (hπ₁ _ _ (hβ n)) (h𝓝.mem_gr.1 (hy₁ n)).1
    rwa [show deg n + (m - deg n - 1) = m - 1 by ring] at h
  · rw [← LinearMap.coe_restrictScalars k, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_units_smul, LinearMap.coe_restrictScalars, lmap_tmk, (h𝓝.mem_gr.1 (hy₁ n)).2, map_zero,
      smul_zero]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_units_smul, bmap_tmk, (memJ _).1 (hπ₂ _) i, map_zero, LinearMap.zero_apply, smul_zero]
  · have hdY : 𝓝.d (evL l Y) = ∑ n ∈ s, (deg n).negOnePow • l (π (β n)) • 𝓝.d (y n) := by
      rw [hY, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_units_smul, map_smul]
    have e : evL l (x - (𝓦.tensor 𝓑).d Y) = ∑ n ∈ s, (l (π (β n)) • evL (β.coord n) x -
        j.negOnePow • (deg n).negOnePow • l (π (β n)) • 𝓝.d (y n)) - evL (l ∘ₗ 𝓑.d) Y := by
      rw [map_sub, evL_d 𝓦 hl, hxπ, ← h𝓝.d_eq, hdY, Finset.sum_sub_distrib, ← Finset.smul_sum,
        sub_add_eq_sub_sub, sub_right_comm]
    rw [e]
    refine sub_mem (sum_mem fun n _ ↦ ?_) (hd𝓑 hl hYq)
    by_cases hj : deg n = j
    · rw [← hj, negOnePow_smul_smul, negOnePow_congr (b := 0) (by
        rw [sub_zero]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (hy₃ n)
    · rw [hl _ hj _ (hπ₁ _ _ (hβ n)), zero_smul, zero_smul, smul_zero, smul_zero, sub_zero]
      exact zero_mem _

end TensorKernel

/-- **Acyclicity of the relative kernel.** Let the kernel of `p` be acyclic for a finite filtration.
Then the elements of `𝓑 ⊗ ker p` which are zero over all `𝓑' i` have a finite filtration with
acyclic graded pieces. It combines the filtration of the kernel with the degree in `𝓑`. -/
theorem exists_tensorKernel (h𝓑 : 𝓑.IsNonneg) (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥)
    {𝓦 : DGModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M} {𝓝 : FilModule 𝓐 W}
    (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) :
    ∃ 𝓝' : FilModule (𝓑.tensor 𝓐) (TMod 𝓑 𝓦.toGrModule), 𝓝'.d = (𝓦.tensor 𝓑).d ∧
      (∀ m x, x ∈ 𝓝'.gr m ↔ x ∈ (𝓦.tensor 𝓑).gr m ∧ lmap 𝓑 (𝓜 := 𝓜) p x = 0 ∧
        ∀ i, bmap 𝓦.toGrModule (φ i) x = 0) ∧
      𝓝'.Acyclic ∧ ∃ K, 𝓝'.fil K = ⊥ := by
  have hsmul : ∀ {i q a} {x : TMod 𝓑 𝓦.toGrModule}, a ∈ (𝓑.tensor 𝓐).gr i →
      x ∈ tensorFil 𝓑 𝓦 𝓝 q → a • x ∈ tensorFil 𝓑 𝓦 𝓝 q ∧
        (0 < i → a • x ∈ tensorFil 𝓑 𝓦 𝓝 (q + 1)) := fun {i q a x} ha hx ↦ by
    refine ParamExt.tensor_alg_induction (p := fun a ↦ a • x ∈ tensorFil 𝓑 𝓦 𝓝 q ∧
      (0 < i → a • x ∈ tensorFil 𝓑 𝓦 𝓝 (q + 1))) ?_ ?_ ?_ ?_ ha
    · rw [zero_smul]
      exact ⟨zero_mem _, fun _ ↦ zero_mem _⟩
    · rintro a b ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
      rw [add_smul]
      exact ⟨add_mem h₁ h₁', fun h ↦ add_mem (h₂ h) (h₂' h)⟩
    · rintro r a ⟨h₁, h₂⟩
      rw [smul_assoc]
      exact ⟨Submodule.smul_mem _ r h₁, fun h ↦ Submodule.smul_mem _ r (h₂ h)⟩
    · rintro i₁ i₂ rfl b hb a ha
      exact tensorFil_smul_aux h𝓑 hb ha hx
  let 𝓝' : FilModule (𝓑.tensor 𝓐) (TMod 𝓑 𝓦.toGrModule) :=
    { gr := relGr 𝓦 𝓜 p φ
      fil := tensorFil 𝓑 𝓦 𝓝
      d := (𝓦.tensor 𝓑).d
      sgn := sg (𝓦.tensor 𝓑).gr 1
      gr_le := fun m x hx j l hl ↦ by
        rw [Nat.zero_sub]
        exact 𝓝.gr_le _ (evL_mem_of_relGr h𝓝 hx hl)
      fil_succ_le := fun q x hx j l hl ↦ 𝓝.fil_anti (by omega) (hx j l hl)
      smul_gr := fun {i j a x} ha hx ↦ by
        obtain ⟨h₁, h₂, h₃⟩ := (mem_relGr 𝓜 p φ).1 hx
        exact (mem_relGr 𝓜 p φ).2 ⟨(𝓦.tensor 𝓑).smul_mem ha h₁, by rw [map_smul, h₂, smul_zero],
          fun l ↦ by rw [bmap_smul, h₃, smul_zero]⟩
      smul_fil := fun ha hx ↦ (hsmul ha hx).1
      smul_fil_succ := fun hi ha hx ↦ (hsmul ha hx).2 hi
      d_gr := d_mem_relGr h𝓝
      d_fil := d_mem_tensorFil h𝓝
      sgn_apply := fun {m x} hx ↦ by
        rw [sg_apply ((mem_relGr 𝓜 p φ).1 hx).1, one_mul]
      d_smul := fun ha _ ↦ (𝓦.tensor 𝓑).d_smul ha _
      d_d := fun _ ↦ (𝓦.tensor 𝓑).d_d _ }
  refine ⟨𝓝', rfl, fun m x ↦ mem_relGr 𝓜 p φ, fun m q x hx hq hdx ↦
    tensorFil_acyclic 𝓜 h𝓑 h𝓝 φ hx hq hdx, ?_⟩
  obtain ⟨K, hK⟩ := h𝓑'
  obtain ⟨K', hK'⟩ := h𝓝.finite
  refine ⟨K' + K.toNat, (Submodule.eq_bot_iff _).2 fun x hx ↦ eq_zero_of_evL fun j l hl ↦ ?_⟩
  rcases le_or_gt K j with hj | hj
  · rw [hl.eq_zero (hK j hj)]
    exact LinearMap.congr_fun (g := 0) (tmk_ext_all fun b w ↦ by
      rw [evL_tmk, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]) x
  · have h := 𝓝.fil_anti (q := K') (by omega) (hx j l hl)
    rwa [hK', Submodule.mem_bot] at h

section RelQuotient

/-- An element of `𝓑 ⊗ 𝓦` can be corrected such that its image in `𝓑 ⊗ 𝓜` has a given value and its
images over all `𝓑' i` do not change, if the values are compatible. -/
theorem exists_lmap_eq_bmap_eq {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M}
    (hp : Function.Surjective p) (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) {y₀ : TMod 𝓑 𝓦} {m : TMod 𝓑 𝓜}
    (h : ∀ i, bmap 𝓜 (φ i) m = lmap (𝓑' i) p (bmap 𝓦 (φ i) y₀)) :
    ∃ y : TMod 𝓑 𝓦, lmap 𝓑 p y = m ∧ ∀ i, bmap 𝓦 (φ i) y = bmap 𝓦 (φ i) y₀ := by
  obtain ⟨y, hy, hy'⟩ := exists_lmap_eq_of_bmap_eq_zero (𝓦 := 𝓦) hp φ
    (x := m - lmap 𝓑 p y₀) fun i ↦ by rw [map_sub, h, lmap_bmap, sub_self]
  exact ⟨y₀ + y, by rw [map_add, hy, add_sub_cancel], fun i ↦ by rw [map_add, hy', add_zero]⟩

/-- A model `S` of the quotient of `𝓑 ⊗ 𝓦` by the elements of `𝓑 ⊗ ker p` which are zero over all
`𝓑' i`. The maps `pr₀` and `pr i` to `𝓑 ⊗ 𝓜` and to `𝓑' i ⊗ 𝓦` are jointly injective. -/
structure RelQuotient (𝓦 : GrModule 𝓐 W) (𝓜 : GrModule 𝓐 M) (p : W →ₗ[A] M)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) (S : Type*) [AddCommGroup S] [Module k S]
    [Module (TAlg 𝓑 𝓐) S] where
  /-- The grading of the quotient. -/
  gr : GrModule (𝓑.tensor 𝓐) S
  /-- The quotient map. -/
  quo : TMod 𝓑 𝓦 →ₗ[TAlg 𝓑 𝓐] S
  /-- The projection to `𝓑 ⊗ 𝓜`. -/
  pr₀ : S →ₗ[TAlg 𝓑 𝓐] TMod 𝓑 𝓜
  /-- The projection to `𝓑' i ⊗ 𝓦`. -/
  pr : ∀ i, S →ₗ[k] TMod (𝓑' i) 𝓦
  surjective : Function.Surjective quo
  quo_mem : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i, quo x ∈ gr.gr i
  exists_of_mem : ∀ i, ∀ y ∈ gr.gr i, ∃ x ∈ (𝓦.tensor 𝓑).gr i, quo x = y
  pr₀_quo : ∀ x, pr₀ (quo x) = lmap 𝓑 p x
  pr_quo : ∀ i x, pr i (quo x) = bmap 𝓦 (φ i) x
  quo_eq_zero : ∀ x, lmap 𝓑 (𝓜 := 𝓜) p x = 0 → (∀ i, bmap 𝓦 (φ i) x = 0) → quo x = 0

/-- The elements of `𝓑 ⊗ ker p` which are zero over all `𝓑' i`, as a submodule over `𝓑 ⊗ 𝓐`. -/
noncomputable def relKer (𝓦 : GrModule 𝓐 W) (𝓜 : GrModule 𝓐 M) (p : W →ₗ[A] M)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) : Submodule (TAlg 𝓑 𝓐) (TMod 𝓑 𝓦) where
  carrier := {x | lmap 𝓑 (𝓜 := 𝓜) p x = 0 ∧ ∀ i, bmap 𝓦 (φ i) x = 0}
  add_mem' h h' := ⟨by rw [map_add, h.1, h'.1, add_zero],
    fun i ↦ by rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨map_zero _, fun _ ↦ map_zero _⟩
  smul_mem' a x h := ⟨by rw [map_smul, h.1, smul_zero], fun i ↦ by rw [bmap_smul, h.2, smul_zero]⟩

universe u v in
/-- The quotient exists. -/
theorem exists_relQuotient {B : Type u} [Ring B] [Algebra k B] {𝓑 : Cdga k B} {W : Type v}
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] (𝓦 : GrModule 𝓐 W)
    (𝓜 : GrModule 𝓐 M) (p : W →ₗ[A] M)
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) :
    ∃ (S : Type (max u v)) (_ : AddCommGroup S) (_ : Module k S) (_ : Module (TAlg 𝓑 𝓐) S)
      (_ : IsScalarTower k (TAlg 𝓑 𝓐) S), Nonempty (RelQuotient 𝓦 𝓜 p φ S) := by
  let U := relKer 𝓦 𝓜 p φ
  have hU : ∀ x ∈ U, ∀ i, (decompose (𝓦.tensor 𝓑).gr x i : TMod 𝓑 𝓦) ∈ U := fun x hx i ↦ by
    refine ⟨?_, fun l ↦ ?_⟩
    · have h := map_decompose_of_homog (f := (lmap 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p).restrictScalars k)
        (lmap_mem p hp) x i
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, hx.1, decompose_zero]
        at h
      exact h
    · have h := map_decompose_of_homog (f := bmap 𝓦 (φ l)) (bmap_mem (φ l)) x i
      rw [hx.2, decompose_zero] at h
      exact h
  let pr : ∀ i, (TMod 𝓑 𝓦 ⧸ U) →ₗ[k] TMod (𝓑' i) 𝓦 := fun i ↦
    (U.restrictScalars k).liftQ (bmap 𝓦 (φ i)) (fun x hx ↦ hx.2 i) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k U).symm.toLinearMap
  exact ⟨TMod 𝓑 𝓦 ⧸ U, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ gr := (𝓦.tensor 𝓑).quot U hU
       quo := U.mkQ
       pr₀ := U.liftQ (lmap 𝓑 p) fun x hx ↦ hx.1
       pr := pr
       surjective := U.mkQ_surjective
       quo_mem := (𝓦.tensor 𝓑).mkQ_mem_quot U hU
       exists_of_mem := (𝓦.tensor 𝓑).exists_of_mem_quot U hU
       pr₀_quo := fun x ↦ rfl
       pr_quo := fun i x ↦ rfl
       quo_eq_zero := fun x h h' ↦ (Submodule.Quotient.mk_eq_zero U).2 ⟨h, h'⟩ }⟩⟩

/-- The maps of words which are induced by `1 ⊗ p` and by `φ ⊗ 1` commute. -/
theorem bmapS_map_lmap {B₁ : Type*} [Ring B₁] [Algebra k B₁] {𝓑₁ : Cdga k B₁} {𝓦 : GrModule 𝓐 W}
    {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M} (φ : CdgaHom 𝓑 𝓑₁)
    (h : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i,
      (lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k x ∈ (𝓜.tensor 𝓑).gr i)
    (h' : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑₁).gr i,
      (lmap 𝓑₁ (𝓜 := 𝓜) p).restrictScalars k x ∈ (𝓜.tensor 𝓑₁).gr i) (z : GSym (𝓦.tensor 𝓑).gr) :
    bmapS 𝓜 φ (GSym.map ((lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k) h z) =
      GSym.map ((lmap 𝓑₁ (𝓜 := 𝓜) p).restrictScalars k) h' (bmapS 𝓦 φ z) := by
  have hc : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i,
      (bmap 𝓜 φ ∘ₗ (lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k) x ∈ (𝓜.tensor 𝓑₁).gr i :=
    fun i x hx ↦ bmap_mem φ i _ (h i x hx)
  exact (GSym.map_map_of_eq h (bmap_mem φ) hc (fun _ ↦ rfl) z).trans
    (GSym.map_map_of_eq (bmap_mem φ) h' hc (lmap_bmap φ p) z).symm

namespace RelQuotient

variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M} {φ : ∀ i, CdgaHom 𝓑 (𝓑' i)}
  {S : Type*} [AddCommGroup S] [Module k S] [Module (TAlg 𝓑 𝓐) S] [IsScalarTower k (TAlg 𝓑 𝓐) S]
  (R : RelQuotient 𝓦 𝓜 p φ S)

omit [IsScalarTower k (TAlg 𝓑 𝓐) S] in
/-- The projections of the quotient are jointly injective. -/
theorem inj (y : S) (h₀ : R.pr₀ y = 0) (h : ∀ i, R.pr i y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := R.surjective y
  exact R.quo_eq_zero x (by rw [← R.pr₀_quo, h₀]) fun i ↦ by rw [← R.pr_quo, h]

omit [IsScalarTower k (TAlg 𝓑 𝓐) S] in
theorem eq_of_pr {y y' : S} (h₀ : R.pr₀ y = R.pr₀ y') (h : ∀ i, R.pr i y = R.pr i y') : y = y' :=
  sub_eq_zero.1 (R.inj _ (by rw [map_sub, h₀, sub_self]) fun i ↦ by rw [map_sub, h, sub_self])

theorem pr₀_mem (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (i : ℤ) (y : S) (hy : y ∈ R.gr.gr i) :
    R.pr₀.restrictScalars k y ∈ (𝓜.tensor 𝓑).gr i := by
  obtain ⟨x, hx, rfl⟩ := R.exists_of_mem i y hy
  rw [LinearMap.restrictScalars_apply, R.pr₀_quo]
  exact lmap_mem p hp i x hx

omit [IsScalarTower k (TAlg 𝓑 𝓐) S] in
theorem pr_mem (i : I) (j : ℤ) (y : S) (hy : y ∈ R.gr.gr j) :
    R.pr i y ∈ (𝓦.tensor (𝓑' i)).gr j := by
  obtain ⟨x, hx, rfl⟩ := R.exists_of_mem j y hy
  rw [R.pr_quo]
  exact bmap_mem (φ i) j x hx

omit [IsScalarTower k (TAlg 𝓑 𝓐) S] in
theorem pr_smul (i : I) (a : TAlg 𝓑 𝓐) (y : S) :
    R.pr i (a • y) = ((φ i).tensor 𝓐).toAlgHom a • R.pr i y := by
  obtain ⟨x, rfl⟩ := R.surjective y
  rw [← map_smul, R.pr_quo, R.pr_quo, bmap_smul]

/-- The map of words which is induced by the quotient map. -/
noncomputable def words : GSym (𝓦.tensor 𝓑).gr →ₐ[k] GSym R.gr.gr :=
  GSym.map (R.quo.restrictScalars k) R.quo_mem

theorem words_surjective : Function.Surjective R.words :=
  GSym.map_surjective_of_gr _ R.exists_of_mem

theorem map_pr₀_words (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i)
    (h : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i,
      (lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k x ∈ (𝓜.tensor 𝓑).gr i) (z : GSym (𝓦.tensor 𝓑).gr) :
    GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp) (R.words z) =
      GSym.map ((lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k) h z :=
  GSym.map_map_of_eq _ _ h R.pr₀_quo z

theorem map_pr_words (i : I) (z : GSym (𝓦.tensor 𝓑).gr) :
    GSym.map (R.pr i) (R.pr_mem i) (R.words z) = bmapS 𝓦 (φ i) z :=
  GSym.map_map_of_eq _ _ (bmap_mem (φ i)) (R.pr_quo i) z

omit [IsScalarTower k (TAlg 𝓑 𝓐) S] in
/-- The kernel of the quotient map is acyclic for a finite filtration. -/
theorem exists_isAcyclicKernel {𝓦 : DGModule 𝓐 W} (R : RelQuotient 𝓦.toGrModule 𝓜 p φ S)
    (h𝓑 : 𝓑.IsNonneg) (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥) {𝓝 : FilModule 𝓐 W}
    (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) :
    ∃ 𝓝' : FilModule (𝓑.tensor 𝓐) (TMod 𝓑 𝓦.toGrModule),
      IsAcyclicKernel (𝓦.tensor 𝓑) R.quo 𝓝' := by
  obtain ⟨𝓝', h₁, h₂, h₃, h₄⟩ := exists_tensorKernel (𝓜 := 𝓜) h𝓑 h𝓑' h𝓝 φ
  refine ⟨𝓝', h₁, fun {m x} ↦ (h₂ m x).trans (and_congr_right fun _ ↦
    ⟨fun h ↦ R.quo_eq_zero x h.1 h.2, fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩), h₃, h₄⟩
  · rw [← R.pr₀_quo, h, map_zero]
  · rw [← R.pr_quo, h, map_zero]

/-- Structures `T i` over `𝓑' i` which are strict over `𝓑' i ⊗ ℓ` induce a structure on the quotient
if for every tuple in `𝓑 ⊗ 𝓦` there is one element of `𝓑 ⊗ 𝓦` whose image is, for all `i`, the
bracket of the images of the tuple. -/
theorem exists_lInfAlgebroid {𝓜 : DGModule 𝓐 M} (R : RelQuotient 𝓦 𝓜.toGrModule p φ S)
    {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p)
    (T : ∀ i, LInfAlgebroid (𝓦.tensor (𝓑' i)))
    (hT : ∀ i, IsStrictHom (T i).toPreLInfAlgebroid (ℓ.tensor (𝓑' i) hℓ).toPreLInfAlgebroid
      (lmap (𝓑' i) p))
    (hT' : ∀ z : GSym (𝓦.tensor 𝓑).gr, ∃ y : TMod 𝓑 𝓦, ∀ i,
      bmap 𝓦 (φ i) y = (T i).q (bmapS 𝓦 (φ i) z)) :
    ∃ s : LInfAlgebroid R.gr,
      (∀ c, R.pr₀ (s.q c) = (ℓ.tensor 𝓑 hℓ).q
        (GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp) c)) ∧
      (∀ i c, R.pr i (s.q c) = (T i).q (GSym.map (R.pr i) (R.pr_mem i) c)) ∧
      ∀ a c, s.Q a c = (ℓ.tensor 𝓑 hℓ).Q a
        (GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp) c) := by
  have hl : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i,
      (lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k x ∈ (𝓜.toGrModule.tensor 𝓑).gr i :=
    lmap_mem p hp
  obtain ⟨q, hq₀, hq⟩ := exists_hom_of_projections (pr₀ := R.pr₀.restrictScalars k) (pr := R.pr)
    R.inj (g₀ := (ℓ.tensor 𝓑 hℓ).q ∘ₗ
      (GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp)).toLinearMap)
    (g := fun i ↦ (T i).q ∘ₗ (GSym.map (R.pr i) (R.pr_mem i)).toLinearMap) fun c ↦ by
      obtain ⟨z, rfl⟩ := R.words_surjective c
      obtain ⟨y₀, hy₀⟩ := hT' z
      obtain ⟨y, hy, hy'⟩ := exists_lmap_eq_bmap_eq (𝓦 := 𝓦) (𝓜 := 𝓜.toGrModule) hp' φ (y₀ := y₀)
        (m := (ℓ.tensor 𝓑 hℓ).q (GSym.map ((lmap 𝓑 p).restrictScalars k) hl z)) fun i ↦ by
          rw [← (LInfAlgebroid.tensor_bmap (φ i) ℓ hℓ).1, hy₀, (hT i).map_q,
            bmapS_map_lmap (φ i) hl (hT i).map_mem]
      refine ⟨R.quo y, ?_, fun i ↦ ?_⟩
      · rw [LinearMap.restrictScalars_apply, R.pr₀_quo, hy, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, R.map_pr₀_words hp hl]
      · rw [R.pr_quo, hy', hy₀, LinearMap.comp_apply, AlgHom.toLinearMap_apply, R.map_pr_words]
  have hq₀' : ∀ c, R.pr₀ (q c) = (ℓ.tensor 𝓑 hℓ).q
    (GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp) c) := hq₀
  have hq' : ∀ i c, R.pr i (q c) = (T i).q (GSym.map (R.pr i) (R.pr_mem i) c) := hq
  obtain ⟨s, hs, hs'⟩ := LInfAlgebroid.exists_of_projections (𝓢 := R.gr) (q := q)
    (fun i c hc ↦ mem_gr_of_projections (R.pr₀_mem hp) R.pr_mem R.inj
      (by
        rw [LinearMap.restrictScalars_apply, hq₀']
        exact (ℓ.tensor 𝓑 hℓ).isHomog_q _ _ (map_mem_wt _ _ _ hc))
      fun l ↦ by
        rw [hq']
        exact (T l).isHomog_q _ _ (map_mem_wt _ _ _ hc))
    (R.inj _ (by rw [hq₀', map_one, (ℓ.tensor 𝓑 hℓ).q_one]) fun i ↦ by
      rw [hq', map_one, (T i).q_one])
    (ℓ.tensor 𝓑 hℓ) R.pr₀ (R.pr₀_mem hp) hq₀' (fun i ↦ (φ i).tensor 𝓐) T R.pr R.pr_mem R.pr_smul hq'
    (fun i a c ↦ by
      obtain ⟨z, rfl⟩ := R.words_surjective c
      rw [R.map_pr₀_words hp hl, R.map_pr_words, (hT i).map_Q,
        ← bmapS_map_lmap (φ i) hl (hT i).map_mem, (LInfAlgebroid.tensor_bmap (φ i) ℓ hℓ).2])
    R.inj
  subst hs
  exact ⟨s, hq₀', hq', hs'⟩

end RelQuotient

end RelQuotient

variable [CharZero k]

/-- **Lifting of structures.** Let `𝓐` and `𝓑` have no nonzero elements of negative degree, and let
the degrees of `𝓑` be bounded. Let `p` be surjective with a kernel which is acyclic for a finite
filtration, and let `𝓦` be graded projective with generators in degrees which are bounded above. Let
structures `t i` over `𝓑' i` be given, such that for every tuple in `𝓑 ⊗ 𝓦` there is one element of
`𝓑 ⊗ 𝓦` whose image is, for all `i`, the bracket of the images of the tuple. Then there is a
structure over `𝓑` which induces all `t i`. -/
theorem StructOver.exists_lift (h𝓐 : 𝓐.IsNonneg) (h𝓑 : 𝓑.IsNonneg)
    (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥) {𝓦 : DGModule 𝓐 W} (𝓔 : DualBasis 𝓦.toGrModule)
    (h𝓔 : 𝓔.BoundedAbove) {𝓜 : DGModule 𝓐 M} {ℓ : LInfAlgebroid 𝓜.toGrModule}
    {hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x} {p : W →ₗ[A] M} (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i)
    (hp' : Function.Surjective p) (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) {𝓝 : FilModule 𝓐 W}
    (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) (φ : ∀ i, CdgaHom 𝓑 (𝓑' i))
    (t : ∀ i, StructOver (𝓑' i) 𝓦 ℓ hℓ p)
    (ht : ∀ z : GSym (𝓦.tensor 𝓑).gr, ∃ y : TMod 𝓑 𝓦.toGrModule, ∀ i,
      bmap 𝓦.toGrModule (φ i) y = (t i).s.q (bmapS 𝓦.toGrModule (φ i) z)) :
    ∃ s : StructOver 𝓑 𝓦 ℓ hℓ p, ∀ i, s.map (φ i) = t i := by
  obtain ⟨S, _, _, _, _, ⟨R⟩⟩ := exists_relQuotient 𝓦.toGrModule 𝓜.toGrModule p hp φ
  obtain ⟨sS, h₁, h₂, h₃⟩ := R.exists_lInfAlgebroid hℓ hp hp' (fun i ↦ (t i).s)
    (fun i ↦ (t i).isStrictHom) ht
  obtain ⟨𝓝', h𝓝'⟩ := R.exists_isAcyclicKernel h𝓑 h𝓑' h𝓝
  have hdS : ∀ x, R.quo ((𝓦.tensor 𝓑).d x) = sS.q (ι R.gr.gr (R.quo x)) := fun x ↦ by
    refine R.eq_of_pr ?_ fun i ↦ ?_
    · rw [R.pr₀_quo, h₁, map_ι, LinearMap.restrictScalars_apply, R.pr₀_quo, lmap_d p hd,
        (ℓ.tensor_spec 𝓑 hℓ).1]
    · rw [R.pr_quo, h₂, map_ι, R.pr_quo, bmap_d, (t i).q_ι]
  obtain ⟨s, hs, hsp⟩ := exists_transfer (h𝓑.tensor h𝓐) (𝓔.tensor 𝓑) h𝓔 sS R.quo R.quo_mem
    R.surjective hdS h𝓝'
  have hl : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i, (lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k x ∈
    (𝓜.tensor 𝓑).gr i := lmap_mem p hp
  refine ⟨⟨s, hs, ⟨hl, fun c ↦ ?_, fun a c ↦ ?_⟩⟩, fun i ↦ (StructOver.eq_map fun z ↦ ?_).symm⟩
  · rw [← R.pr₀_quo, hsp.map_q, h₁]
    exact congrArg _ (R.map_pr₀_words hp hl c)
  · rw [hsp.map_Q, h₃]
    exact congrArg _ (R.map_pr₀_words hp hl c)
  · change _ = bmap _ _ (s.q z)
    rw [← R.pr_quo, hsp.map_q, h₂]
    exact congrArg _ (R.map_pr_words i z).symm

/-- **Lifting of morphisms.** Let `𝓐` and `𝓑` have no nonzero elements of negative degree, and let
the degrees of `𝓑` be bounded. Let `p'` be surjective with a kernel which is acyclic for a finite
filtration, and let `𝓦` be graded projective with generators in degrees which are bounded above. Let
`L∞`-morphisms `G i` over `𝓑' i` be given, such that for every tuple in `𝓑 ⊗ 𝓦` there is one element
of `𝓑 ⊗ 𝓦'` whose image is, for all `i`, the value of `G i` on the images of the tuple. Then there
is an `L∞`-morphism over `𝓑` which induces all `G i`. -/
theorem HomOver.exists_lift (h𝓐 : 𝓐.IsNonneg) (h𝓑 : 𝓑.IsNonneg)
    (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥) {𝓦 : DGModule 𝓐 W} (𝓔 : DualBasis 𝓦.toGrModule)
    (h𝓔 : 𝓔.BoundedAbove) {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M} {s : LInfAlgebroid 𝓦.toGrModule}
    {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x} {s' : LInfAlgebroid 𝓦'.toGrModule}
    {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x} {ℓ : LInfAlgebroid 𝓜.toGrModule}
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
    (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) (G : ∀ i, HomOver (𝓑' i) s hs s' hs' 𝓜 p p')
    (hG : ∀ z : GSym (𝓦.tensor 𝓑).gr, ∃ y : TMod 𝓑 𝓦'.toGrModule, ∀ i,
      bmap 𝓦'.toGrModule (φ i) y = (G i).F.F (bmapS 𝓦.toGrModule (φ i) z)) :
    ∃ F : HomOver 𝓑 s hs s' hs' 𝓜 p p', ∀ i z,
      (G i).F.F (bmapS 𝓦.toGrModule (φ i) z) = bmap 𝓦'.toGrModule (φ i) (F.F.F z) := by
  obtain ⟨S, _, _, _, _, ⟨R⟩⟩ := exists_relQuotient 𝓦'.toGrModule 𝓜.toGrModule p' hp'.map_mem φ
  have hpB := hp.tensor 𝓑 hs hℓ
  have hpB' := hp'.tensor 𝓑 hs' hℓ
  obtain ⟨sS, h₁, h₂, h₃⟩ := R.exists_lInfAlgebroid hℓ hp'.map_mem hp''
    (fun i ↦ s'.tensor (𝓑' i) hs') (fun i ↦ hp'.tensor (𝓑' i) hs' hℓ)
    fun z ↦ ⟨(s'.tensor 𝓑 hs').q z, fun i ↦ ((LInfAlgebroid.tensor_bmap (φ i) s' hs').1 z).symm⟩
  obtain ⟨𝓝', h𝓝'⟩ := R.exists_isAcyclicKernel h𝓑 h𝓑' h𝓝
  -- the quotient map is strict
  have hmk : IsStrictHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid sS.toPreLInfAlgebroid R.quo := by
    refine ⟨R.quo_mem, fun c ↦ R.eq_of_pr ?_ fun i ↦ ?_, fun a c ↦ ?_⟩
    · rw [R.pr₀_quo, h₁, hpB'.map_q]
      exact congrArg _ (R.map_pr₀_words hp'.map_mem hpB'.map_mem c).symm
    · rw [R.pr_quo, h₂, ← (LInfAlgebroid.tensor_bmap (φ i) s' hs').1]
      exact congrArg _ (R.map_pr_words i c).symm
    · rw [h₃, hpB'.map_Q]
      exact congrArg _ (R.map_pr₀_words hp'.map_mem hpB'.map_mem c).symm
  -- the morphism to the quotient
  obtain ⟨F, hF₀, hF⟩ := exists_hom_of_projections (pr₀ := R.pr₀.restrictScalars k) (pr := R.pr)
    R.inj (g₀ := (lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k ∘ₗ letter (𝓦.tensor 𝓑).gr)
    (g := fun i ↦ (G i).F.F ∘ₗ (bmapS 𝓦.toGrModule (φ i)).toLinearMap) fun z ↦ by
      obtain ⟨y₀, hy₀⟩ := hG z
      obtain ⟨y, hy, hy'⟩ := exists_lmap_eq_bmap_eq (𝓦 := 𝓦'.toGrModule) (𝓜 := 𝓜.toGrModule) hp'' φ
        (y₀ := y₀) (m := lmap 𝓑 p (letter _ z)) fun i ↦ by
          rw [hy₀, (G i).comp_eq, bmapS, GSym.letter_map, lmap_bmap]
      refine ⟨R.quo y, ?_, fun i ↦ ?_⟩
      · rw [LinearMap.restrictScalars_apply, R.pr₀_quo, hy]
        rfl
      · rw [R.pr_quo, hy', hy₀]
        rfl
  have hF₀' : ∀ z, R.pr₀ (F z) = lmap 𝓑 p (letter _ z) := hF₀
  have hF' : ∀ i z, R.pr i (F z) = (G i).F.F (bmapS 𝓦.toGrModule (φ i) z) := hF
  have hF1 : F 1 = 0 := R.inj _ (by rw [hF₀', letter_one, map_zero]) fun i ↦ by
    rw [hF', map_one, (G i).F.F_one]
  have hFh : IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) R.gr.gr 0 F := fun i c hc ↦
    mem_gr_of_projections (R.pr₀_mem hp'.map_mem) R.pr_mem R.inj
      (by
        rw [LinearMap.restrictScalars_apply, hF₀']
        exact hpB.map_mem _ _ (isHomog_letter i c hc))
      fun l ↦ by
        rw [hF']
        exact (G l).F.isHomog_F _ _ (map_mem_wt _ _ _ hc)
  have hFl : IsLin (𝓦.tensor 𝓑).toGrModule 0 F := fun i a ha x c ↦ by
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    refine R.eq_of_pr ?_ fun l ↦ ?_
    · have h : letter (𝓦.tensor 𝓑).gr (ι _ (a • x) * c) =
          a • letter (𝓦.tensor 𝓑).gr (ι _ x * c) := by
        rw [letter_ι_mul, letter_ι_mul, smul_comm]
      rw [R.pr₀.map_smul, hF₀', hF₀', h, (lmap 𝓑 p).map_smul]
    · have h : ∀ y, bmapS 𝓦.toGrModule (φ l) (ι (𝓦.tensor 𝓑).gr y * c) =
          ι (𝓦.tensor (𝓑' l)).gr (bmap 𝓦.toGrModule (φ l) y) * bmapS 𝓦.toGrModule (φ l) c :=
        fun y ↦ by
          rw [map_mul]
          exact congrArg (· * _) (map_ι _ _ y)
      have h' := (G l).F.isLin_F (((φ l).tensor 𝓐).map_mem ha) (bmap 𝓦.toGrModule (φ l) x)
        (bmapS 𝓦.toGrModule (φ l) c)
      rw [zero_mul, Int.negOnePow_zero, one_smul] at h'
      rw [R.pr_smul, hF', hF', h, h, bmap_smul]
      exact h'
  have hE₀ : ∀ c, GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp'.map_mem) (expo F c) =
      GSym.map ((lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k) hpB.map_mem c := fun c ↦ by
    have e : R.pr₀.restrictScalars k ∘ₗ F =
        (lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k ∘ₗ letter (𝓦.tensor 𝓑).gr :=
      LinearMap.ext hF₀
    rw [GSym.map_expo hFh hF1, e]
    exact expo_comp_letter _ hpB.map_mem c
  have hE : ∀ i c, GSym.map (R.pr i) (R.pr_mem i) (expo F c) =
      expo (G i).F.F (bmapS 𝓦.toGrModule (φ i) c) := fun i c ↦ by
    have e : R.pr i ∘ₗ F = (G i).F.F ∘ₗ (bmapS 𝓦.toGrModule (φ i)).toLinearMap :=
      LinearMap.ext (hF i)
    rw [GSym.map_expo hFh hF1, e]
    exact (expo_map (bmap_mem (φ i)) (G i).F.F c).symm
  let P : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid sS.toPreLInfAlgebroid :=
    { F := F
      F_one := hF1
      isHomog_F := hFh
      isLin_F := hFl
      map_q := fun c ↦ by
        refine R.eq_of_pr ?_ fun i ↦ ?_
        · rw [h₁, hE₀, hF₀', letter_coder, hpB.map_q]
        · have e : bmapS 𝓦.toGrModule (φ i) (coder (s.tensor 𝓑 hs).q c) =
              coder (s.tensor (𝓑' i) hs).q (bmapS 𝓦.toGrModule (φ i) c) :=
            map_coder _ (bmap_mem (φ i))
              (fun z ↦ ((LInfAlgebroid.tensor_bmap (φ i) s hs).1 z).symm) c
          rw [h₂, hE, hF', e]
          exact (G i).F.map_q _
      map_Q := fun a c ↦ by rw [h₃, hE₀, hpB.map_Q] }
  obtain ⟨F', hF''⟩ := LInfHom.exists_lift (h𝓑.tensor h𝓐) (𝓔.tensor 𝓑) h𝓔 (s.tensor_spec 𝓑 hs).1
    (s'.tensor_spec 𝓑 hs').1 hmk R.surjective h𝓝' P
  refine ⟨⟨F', fun z ↦ ?_⟩, fun i z ↦ ?_⟩
  · rw [← R.pr₀_quo, hF'']
    exact hF₀ z
  · rw [← R.pr_quo, hF'']
    exact (hF i z).symm

end Field

end HolFol
