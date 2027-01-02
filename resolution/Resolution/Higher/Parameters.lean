module

public import HolFol.Filling
public import Resolution.Higher.Lifting

/-!
# Weights of families of `L∞`-morphisms

Let `𝓑` be a graded-commutative dg algebra of parameters, for example the algebra of polynomial
forms on a simplex. The `L∞`-morphisms from `𝓑 ⊗ s` to `𝓑 ⊗ s'` over `𝓑 ⊗ 𝓐` are the families of
`L∞`-morphisms from `s` to `s'` that are parametrized by `𝓑`. If the modules have weights, then the
products `b ⊗ x` have the weight of `x`: the parameters have the weight zero (`tensorWeight`).

A multilinear map on `𝓑 ⊗ 𝓦` has the weight `e` if and only if its coefficients, the values on the
words of `𝓦`, have this property (`hasWeight_tensor_iff`). So the image of a family of weight zero
under a homomorphism of the parameters has weight zero (`HasWeight.map`). The scalar extension of a
structure of weight zero has weight zero (`HasWeight.tensor`).

The main result is the relative lifting theorem with weights
(`IsWeightedOver.exists_lift`): families of weight zero over algebras `𝓑' i` that are compatible
with each other come from one family of weight zero over `𝓑`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### The weights of a scalar extension -/

section Tensor

variable {k A B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}
  {𝒰 : ℤ → Submodule k W} {X : Type*} [AddCommGroup X] [Module k X]

variable (𝓑 𝓦 𝒰) in
/-- The elements of weight `d` of `𝓑 ⊗ 𝓦`: the sums of products `b ⊗ x` with `x` of weight `d`. The
parameters in `𝓑` have the weight zero. -/
def tensorWeight (d : ℤ) : Submodule k (TMod 𝓑 𝓦) :=
  .span k {y | ∃ b, ∃ x ∈ 𝒰 d, y = tmk 𝓑 𝓦 b x}

theorem tmk_mem_tensorWeight {d : ℤ} (b : B) {x : W} (hx : x ∈ 𝒰 d) :
    tmk 𝓑 𝓦 b x ∈ tensorWeight 𝓑 𝓦 𝒰 d := Submodule.subset_span ⟨b, x, hx, rfl⟩

/-- To show that a linear map sends the elements of weight `d` to a submodule, it is enough to
consider products. -/
theorem map_mem_of_mem_tensorWeight (f : TMod 𝓑 𝓦 →ₗ[k] X) (S : Submodule k X) {d : ℤ}
    (h : ∀ b, ∀ x ∈ 𝒰 d, f (tmk 𝓑 𝓦 b x) ∈ S) {y : TMod 𝓑 𝓦} (hy : y ∈ tensorWeight 𝓑 𝓦 𝒰 d) :
    f y ∈ S := by
  have key : tensorWeight 𝓑 𝓦 𝒰 d ≤ S.comap f := Submodule.span_le.2 (by
    rintro _ ⟨b, x, hx, rfl⟩
    exact h b x hx)
  exact key hy

variable [Decomposition 𝒰]

variable (𝓑 𝓦 𝒰) in
/-- The elements of given weight form a grading of `𝓑 ⊗ 𝓦`. -/
theorem isInternal_tensorWeight : IsInternal (tensorWeight 𝓑 𝓦 𝒰) := by
  let π (d : ℤ) : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑 𝓦 :=
    (LinearMap.lTensor B (degCut 𝒰 (· = d)) : B ⊗[k] W →ₗ[k] B ⊗[k] W)
  have hπ (d b x) : π d (tmk 𝓑 𝓦 b x) = tmk 𝓑 𝓦 b (degCut 𝒰 (· = d) x) := rfl
  refine isInternal_of_projections π (fun d y hy ↦ ?_) (fun d y hy e he ↦ ?_) fun y ↦ ?_
  · refine sub_eq_zero.1 ((Submodule.mem_bot k).1 (map_mem_of_mem_tensorWeight (π d - .id) ⊥
      (fun b x hx ↦ (Submodule.mem_bot k).2 ?_) hy))
    rw [LinearMap.sub_apply, hπ, degCut_self hx, LinearMap.id_apply, sub_self]
  · refine (Submodule.mem_bot k).1 (map_mem_of_mem_tensorWeight (π e) ⊥
      (fun b x hx ↦ (Submodule.mem_bot k).2 ?_) hy)
    rw [hπ, degCut_ne hx he.symm, map_zero]
  · refine TensorProduct.inductionOn (motive := fun y : B ⊗[k] W ↦
      (y : TMod 𝓑 𝓦) ∈ ⨆ d, tensorWeight 𝓑 𝓦 𝒰 d) y (fun b x ↦ ?_) fun y z hy hz ↦ add_mem hy hz
    change tmk 𝓑 𝓦 b x ∈ _
    induction x using Decomposition.inductionOn 𝒰 with
    | zero => rw [map_zero]; exact zero_mem _
    | @homogeneous d x => exact Submodule.mem_iSup_of_mem d (tmk_mem_tensorWeight b x.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The grading of `𝓑 ⊗ 𝓦` by the weights. -/
instance : Decomposition (tensorWeight 𝓑 𝓦 𝒰) :=
  (isInternal_tensorWeight 𝓑 𝓦 𝒰).chooseDecomposition

theorem decompose_tmk (b : B) (x : W) (d : ℤ) :
    (decompose (tensorWeight 𝓑 𝓦 𝒰) (tmk 𝓑 𝓦 b x) d : TMod 𝓑 𝓦) =
      tmk 𝓑 𝓦 b (decompose 𝒰 x d : W) :=
  (map_decompose_of_homog (𝒳 := 𝒰) (𝒴 := tensorWeight 𝓑 𝓦 𝒰) (f := tmk 𝓑 𝓦 b)
    (fun _ _ hx ↦ tmk_mem_tensorWeight b hx) x d).symm

omit [Decomposition 𝒰] in
/-- The homomorphisms of the parameters preserve the weights. -/
theorem bmap_mem_tensorWeight (φ : CdgaHom 𝓑 𝓑') {d : ℤ} {y : TMod 𝓑 𝓦}
    (hy : y ∈ tensorWeight 𝓑 𝓦 𝒰 d) : bmap 𝓦 φ y ∈ tensorWeight 𝓑' 𝓦 𝒰 d :=
  map_mem_of_mem_tensorWeight _ _ (fun b x hx ↦ by
    rw [bmap_tmk]
    exact tmk_mem_tensorWeight _ hx) hy

variable [IsScalarTower k A W]

/-- The weights of `𝓑 ⊗ 𝓦` are compatible with the degrees. -/
theorem compatible_tensorWeight (h : Compatible 𝓦.gr 𝒰) :
    Compatible (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) := fun i y hy d ↦ by
  rw [← degCut_eq]
  refine map_mem_of_mem_tmodGr _ _ (fun j l hij b hb x hx ↦ ?_) hy
  rw [degCut_eq, decompose_tmk, ← hij]
  exact tmk_mem hb (h l x hx d)

omit [Decomposition 𝒰] in
theorem incS_mem_wordWeight {D : ℤ} {c : GSym 𝓦.gr} (hc : c ∈ wordWeight 𝓦.gr 𝒰 D) :
    incS 𝓑 𝓦 c ∈ wordWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) D :=
  map_mem_wordWeight _ (fun _ _ hx ↦ tmk_mem_tensorWeight 1 hx) hc

omit [Decomposition 𝒰] in
theorem bmapS_mem_wordWeight (φ : CdgaHom 𝓑 𝓑') {D : ℤ} {c : GSym (𝓦.tensor 𝓑).gr}
    (hc : c ∈ wordWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) D) :
    bmapS 𝓦 φ c ∈ wordWeight (𝓦.tensor 𝓑').gr (tensorWeight 𝓑' 𝓦 𝒰) D :=
  map_mem_wordWeight _ (fun _ _ hx ↦ bmap_mem_tensorWeight φ hx) hc

variable {𝒜 : ℤ → Submodule k A}

variable (𝓐 𝓑 𝒜) in
/-- The elements of weight `d` of `𝓑 ⊗ 𝓐`: the sums of products `b ⊗ a` with `a` of weight `d` and
homogeneous for the degree. -/
def tensorCoeffWeight (d : ℤ) : Submodule k (TAlg 𝓑 𝓐) :=
  .span k {y | ∃ i, ∃ b, ∃ a ∈ 𝓐.gr i ⊓ 𝒜 d, y = tm 𝓑 𝓐 b a}

/-- Every homogeneous element of `𝓑 ⊗ 𝓐` is a sum of elements that also have a weight, if this is
true for `𝓐`. -/
theorem tensorCoeffWeight_span (span : ∀ i, 𝓐.gr i ≤ ⨆ d, 𝓐.gr i ⊓ 𝒜 d) (i : ℤ) :
    (𝓑.tensor 𝓐).gr i ≤ ⨆ d, (𝓑.tensor 𝓐).gr i ⊓ tensorCoeffWeight 𝓐 𝓑 𝒜 d := fun y hy ↦ by
  refine map_mem_of_mem_tensorGr .id _ (fun j l hij b hb a ha ↦ ?_) hy
  have key : (⨆ d, 𝓐.gr l ⊓ 𝒜 d) ≤
      (⨆ d, (𝓑.tensor 𝓐).gr i ⊓ tensorCoeffWeight 𝓐 𝓑 𝒜 d).comap (tm 𝓑 𝓐 b) :=
    iSup_le fun d a ha ↦ Submodule.mem_iSup_of_mem d
      ⟨hij ▸ tm_mem hb ha.1, Submodule.subset_span ⟨l, b, a, ha, rfl⟩⟩
  exact key (span l ha)

omit [Decomposition 𝒰] in
/-- The weight of a product of an element of `𝓑 ⊗ 𝓐` and an element of `𝓑 ⊗ 𝓦` is the sum of the
weights. -/
theorem tensorCoeffWeight_smul_mem (smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e))
    {d e : ℤ} {a : TAlg 𝓑 𝓐} {y : TMod 𝓑 𝓦} (ha : a ∈ tensorCoeffWeight 𝓐 𝓑 𝒜 d)
    (hy : y ∈ tensorWeight 𝓑 𝓦 𝒰 e) : a • y ∈ tensorWeight 𝓑 𝓦 𝒰 (d + e) := by
  have le : tensorCoeffWeight 𝓐 𝓑 𝒜 d ≤
      (tensorWeight 𝓑 𝓦 𝒰 (d + e)).comap ((tensorSmulL 𝓑 𝓦).flip y) := Submodule.span_le.2 (by
    rintro _ ⟨i, b, a, ha, rfl⟩
    change tensorSmulL 𝓑 𝓦 (tm 𝓑 𝓐 b a) y ∈ tensorWeight 𝓑 𝓦 𝒰 (d + e)
    refine map_mem_of_mem_tensorWeight _ _ (fun b' x hx ↦ ?_) hy
    rw [tensorSmulL_apply]
    induction b' using Decomposition.inductionOn 𝓑.gr with
    | zero => simp
    | add b₁ b₂ h h' => rw [map_add, LinearMap.add_apply, smul_add]; exact add_mem h h'
    | homogeneous b' =>
      rw [tm_smul_tmk ha.1 b'.2]
      exact units_smul_mem _ _ (tmk_mem_tensorWeight _ (smul_mem ha.2 hx)))
  exact le ha

/-- The weights of `𝓑 ⊗ 𝓦` are compatible with the degrees and with the weights of the
coefficients. -/
theorem IsWeightedModule.tensor (h : IsWeightedModule 𝒜 𝓦 𝒰) :
    IsWeightedModule (tensorCoeffWeight 𝓐 𝓑 𝒜) (𝓦.tensor 𝓑) (tensorWeight 𝓑 𝓦 𝒰) :=
  ⟨compatible_tensorWeight h.compatible, tensorCoeffWeight_smul_mem h.smul_mem⟩

end Tensor

/-! ### The weights of multilinear maps and of families of morphisms -/

section Maps

variable {k A B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  {𝒜 : ℤ → Submodule k A} {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']

omit [Decomposition 𝒰] in
private theorem tm_one_smul_mem {𝓦 : GrModule 𝓐 W} (b : B) {d : ℤ} {y : TMod 𝓑 𝓦}
    (hy : y ∈ tensorWeight 𝓑 𝓦 𝒰 d) : tm 𝓑 𝓐 b 1 • y ∈ tensorWeight 𝓑 𝓦 𝒰 d := by
  refine map_mem_of_mem_tensorWeight (tensorSmulL 𝓑 𝓦 (tm 𝓑 𝓐 b 1)) _ (fun b' x hx ↦ ?_) hy
  rw [tensorSmulL_apply, ParamExt.tm_one_smul_tmk]
  exact tmk_mem_tensorWeight _ hx

omit [Decomposition 𝒰] [Decomposition 𝒰'] in
/-- If the values of a multilinear map on the words of `𝓦` have the right weights, then the same
holds for the values on the words in the products `b ⊗ x`: the parameters can be moved out. -/
private theorem mem_tensorWeight_of_incS {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'}
    (h : Compatible 𝒰 𝓦.gr) {D : ℤ} {c : GSym (𝓦.tensor 𝓑).gr}
    (hc : WeightedWord (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) D c) {m e : ℤ}
    {F : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦'} (hF : IsLin (𝓦.tensor 𝓑) m F)
    (H : ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D, F (incS 𝓑 𝓦 c) ∈ tensorWeight 𝓑 𝓦' 𝒰' (D + e)) :
    F c ∈ tensorWeight 𝓑 𝓦' 𝒰' (D + e) := by
  induction hc generalizing m e F with
  | one =>
    have := H 0 1 one_mem_wordWeight
    rwa [map_one] at this
  | @cons i d D y c hy hy' hc ih =>
    refine map_mem_of_mem_tensorWeight ((GSym.curry F).flip c) _ (fun b x hx ↦ ?_) hy'
    induction b using Decomposition.inductionOn 𝓑.gr with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero]; exact zero_mem _
    | add b b' hb hb' => rw [map_add, LinearMap.add_apply, map_add]; exact add_mem hb hb'
    | @homogeneous j b =>
      refine h.induction (P := fun x _ ↦ (GSym.curry F).flip c (tmk 𝓑 𝓦 b x) ∈ _)
        (by rw [map_zero, map_zero]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [map_add, map_add]; exact add_mem hx hy) (fun l x hx hl ↦ ?_) hx
      have key := ih (F := GSym.curry F (tmk 𝓑 𝓦 1 x)) (e := d + e)
        (hF.curry (tmk_one_mem (𝓑 := 𝓑) hl)) fun D' c' hc' ↦ by
          have := H (d + D') _ (ι_mul_mem_wordWeight_of_mem hl hx hc')
          rwa [ParamExt.incS_ι_mul, add_comm d, add_assoc] at this
      rw [LinearMap.flip_apply, GSym.curry_apply, ← ParamExt.tm_one_smul_one_tmk,
        hF (ParamExt.tm_one_mem b.2), add_comm d, add_assoc]
      exact units_smul_mem _ _ (tm_one_smul_mem _ key)

omit [Decomposition 𝒰] [Decomposition 𝒰'] in
/-- Let the components of given degree of an element of weight `d` of `𝓦` have the weight `d`. A
multilinear map on `𝓑 ⊗ 𝓦` has the weight `e` if and only if its values on the words of `𝓦` of total
weight `D` have the weight `D + e`. -/
theorem hasWeight_tensor_iff {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'} (h : Compatible 𝒰 𝓦.gr)
    {m e : ℤ} {F : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦'} (hF : IsLin (𝓦.tensor 𝓑) m F) :
    HasWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) (tensorWeight 𝓑 𝓦' 𝒰') e F ↔
      ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D, F (incS 𝓑 𝓦 c) ∈ tensorWeight 𝓑 𝓦' 𝒰' (D + e) := by
  refine ⟨fun H D c hc ↦ H D _ (incS_mem_wordWeight hc), fun H D c hc ↦ ?_⟩
  have le : wordWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦 𝒰) D ≤
      (tensorWeight 𝓑 𝓦' 𝒰' (D + e)).comap F :=
    Submodule.span_le.2 fun c hc ↦ mem_tensorWeight_of_incS h hc hF H
  exact le hc

variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

/-- **The weight of a scalar extension.** If the brackets of a structure have weight zero, then so
do the brackets of its scalar extension by parameters. -/
theorem HasWeight.tensor (h : IsWeightedModule 𝒜 𝓦.toGrModule 𝒰)
    (hq : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q) :
    HasWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦.toGrModule 𝒰) (tensorWeight 𝓑 𝓦.toGrModule 𝒰) 0
      (s.tensor 𝓑 hs).q := by
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let hc : Compatible (V.tensor 𝓑).gr (tensorWeight 𝓑 V 𝒰) := compatible_tensorWeight h.compatible
  let q : GSym (V.tensor 𝓑).gr →ₗ[k] TMod 𝓑 V := (s.tensor 𝓑 hs).q
  have hqB : ParamExt.BLeib q :=
    ParamExt.bLeib_of_pre (𝓦 := V) (ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) s hs)
  have hqB' : ParamExt.BLeib (weightProj hc (tensorWeight 𝓑 V 𝒰) 0 q) := by
    intro i b hb y c
    induction y using Decomposition.inductionOn (tensorWeight 𝓑 V 𝒰) with
    | zero => simp
    | add y y' hy hy' => simp only [smul_add, map_add, add_mul, hy, hy']; abel
    | @homogeneous e y =>
      let _ := wordDecomposition hc
      induction c using Decomposition.inductionOn
        (wordWeight (V.tensor 𝓑).gr (tensorWeight 𝓑 V 𝒰)) with
      | zero => simp
      | add c c' hc hc' => simp only [mul_add, map_add, smul_add, add_smul, hc, hc']; abel
      | @homogeneous D c =>
        rw [weightProj_apply hc (ι_mul_mem_wordWeight hc (tm_one_smul_mem b y.2) c.2),
          weightProj_apply hc (ι_mul_mem_wordWeight hc y.2 c.2), hqB hb, decompose_add,
          DirectSum.add_apply, Submodule.coe_add]
        congr 1
        · rw [← degCut_eq, map_units_smul, degCut_eq]
          exact congrArg (i.negOnePow • ·) (map_decompose_of_homog (𝒳 := tensorWeight 𝓑 V 𝒰)
            (𝒴 := tensorWeight 𝓑 V 𝒰) (f := tensorSmulL 𝓑 V (tm 𝓑 𝓐 b 1))
            (fun _ _ hx ↦ tm_one_smul_mem b hx) _ _).symm
        · by_cases hD : D = 0
          · subst hD
            rw [add_zero, add_zero]
            exact decompose_of_mem_same _ (Submodule.smul_mem _ _ (tm_one_smul_mem _ y.2))
          · rw [counit_eq_zero_of_mem_wordWeight c.2 hD, zero_smul]
            simp
  refine (hasWeight_iff_weightProj_eq hc).2 (ParamExt.bracket_ext_id hqB' hqB fun c ↦ ?_)
  refine LinearMap.congr_fun (f := weightProj hc (tensorWeight 𝓑 V 𝒰) 0 q ∘ₗ
    (incS 𝓑 V).toLinearMap) (g := q ∘ₗ (incS 𝓑 V).toLinearMap)
    (hom_ext_wordWeight h.compatible fun D c hD ↦ ?_) c
  change weightProj hc (tensorWeight 𝓑 V 𝒰) 0 q (incS 𝓑 V c) = q (incS 𝓑 V c)
  have e : q (incS 𝓑 V c) = tmk 𝓑 V 1 (s.q c) := (s.tensor_spec 𝓑 hs).2.1 c
  rw [weightProj_apply hc (incS_mem_wordWeight hD), e,
    decompose_of_mem_same _ (tmk_mem_tensorWeight 1 (hq D c hD))]

omit [Decomposition 𝒰] [Decomposition 𝒰'] in
/-- **Change of parameters.** The image of a family of morphisms of weight zero under a homomorphism
of the algebras of parameters has weight zero. -/
theorem HasWeight.map [Algebra ℚ k] (h : Compatible 𝒰 𝓦.gr) (φ : CdgaHom 𝓑 𝓑')
    {F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    (hF : HasWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦.toGrModule 𝒰)
      (tensorWeight 𝓑 𝓦'.toGrModule 𝒰') 0 F.F) :
    HasWeight (𝓦.tensor 𝓑').gr (tensorWeight 𝓑' 𝓦.toGrModule 𝒰)
      (tensorWeight 𝓑' 𝓦'.toGrModule 𝒰') 0 (F.map φ).F :=
  (hasWeight_tensor_iff h (F.map φ).isLin_F).2 fun D c hc ↦ by
    rw [← bmapS_incS φ, F.map_spec]
    exact bmap_mem_tensorWeight φ (hF D _ (incS_mem_wordWeight hc))

end Maps

/-! ### The relative lifting theorem with weights -/

section Over

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {I : Type*} {B' : I → Type*} [∀ i, Ring (B' i)] [∀ i, Algebra k (B' i)]
  {𝓑' : ∀ i, Cdga k (B' i)}
  {𝒜 : ℤ → Submodule k A} {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']
  {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {ℓ : LInfAlgebroid 𝓜.toGrModule} {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}

variable (𝒜 𝒰 𝒰' s s' p p') in
/-- The weights of two structures of an `L∞`-algebroid over a common target are compatible: the
weights of the two modules are compatible with the degrees and with the weights of the
coefficients, the brackets of both structures have weight zero, the kernel of `p'` is graded by the
weights, and for every element `x` of weight `D` of the first module there is an element of weight
`D` of the second module with the same image in the target. -/
structure IsWeightedOver : Prop where
  /-- Every homogeneous coefficient is a sum of coefficients that also have a weight. -/
  span : ∀ i, 𝓐.gr i ≤ ⨆ d, 𝓐.gr i ⊓ 𝒜 d
  source : IsWeightedModule 𝒜 𝓦.toGrModule 𝒰
  target : IsWeightedModule 𝒜 𝓦'.toGrModule 𝒰'
  source_q : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q
  target_q : HasWeight 𝓦'.gr 𝒰' 𝒰' 0 s'.q
  ker : ∀ x, p' x = 0 → ∀ D, p' (decompose 𝒰' x D : W') = 0
  lift : ∀ D, ∀ x ∈ 𝒰 D, ∃ y ∈ 𝒰' D, p' y = p x

/-- If the kernel of `p'` is graded by the weights, then so is the kernel of `1 ⊗ p'`. -/
private theorem lmap_decompose_eq_zero {𝓦' : GrModule 𝓐 W'} {𝓜 : GrModule 𝓐 M}
    (ker : ∀ x, p' x = 0 → ∀ D, p' (decompose 𝒰' x D : W') = 0) {y : TMod 𝓑 𝓦'}
    (hy : lmap 𝓑 (𝓜 := 𝓜) p' y = 0) (D : ℤ) :
    lmap 𝓑 (𝓜 := 𝓜) p' (decompose (tensorWeight 𝓑 𝓦' 𝒰') y D : TMod 𝓑 𝓦') = 0 := by
  refine eq_zero_of_evL fun j l _ ↦ ?_
  have hl : ∀ d, ∀ y ∈ tensorWeight 𝓑 𝓦' 𝒰' d, evL l y ∈ 𝒰' d := fun d y hy ↦
    map_mem_of_mem_tensorWeight _ _ (fun b x hx ↦ by
      rw [evL_tmk]
      exact Submodule.smul_mem _ _ hx) hy
  rw [evL_lmap, map_decompose_of_homog hl]
  exact ker _ (by rw [← evL_lmap (𝓜 := 𝓜), hy, map_zero]) D

omit [Decomposition 𝒰] [Decomposition 𝒰'] in
/-- The condition on the images of the elements of weight `D` holds for the scalar extensions. -/
private theorem exists_lmap_eq {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'} {𝓜 : GrModule 𝓐 M}
    (lift : ∀ D, ∀ x ∈ 𝒰 D, ∃ y ∈ 𝒰' D, p' y = p x) {D : ℤ} {x : TMod 𝓑 𝓦}
    (hx : x ∈ tensorWeight 𝓑 𝓦 𝒰 D) :
    ∃ y ∈ tensorWeight 𝓑 𝓦' 𝒰' D, lmap 𝓑 (𝓜 := 𝓜) p' y = lmap 𝓑 (𝓜 := 𝓜) p x :=
  map_mem_of_mem_tensorWeight ((lmap 𝓑 (𝓜 := 𝓜) p).restrictScalars k)
    ((tensorWeight 𝓑 𝓦' 𝒰' D).map ((lmap 𝓑 (𝓜 := 𝓜) p').restrictScalars k)) (fun b x hx ↦ by
      obtain ⟨y, hy, e⟩ := lift D x hx
      refine ⟨tmk 𝓑 𝓦' b y, tmk_mem_tensorWeight b hy, ?_⟩
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, lmap_tmk, lmap_tmk, e])
    hx

/-- **Relative lifting with weights.** Let `𝓐` and `𝓑` have no nonzero elements of negative degree,
and let the degrees of `𝓑` be bounded. Let `p'` be surjective with a kernel that is acyclic for a
finite filtration, and let `𝓦` be graded projective with generators in degrees that are bounded
above. Let the two structures have compatible weights over the common target. Let morphisms `G i` of
weight zero over `𝓑' i` be given such that for every tuple in `𝓑 ⊗ 𝓦` there is one element of
`𝓑 ⊗ 𝓦'` whose image is, for all `i`, the value of `G i` on the images of the tuple. Then there is a
morphism of weight zero over `𝓑` that induces all `G i`. -/
theorem IsWeightedOver.exists_lift [CharZero k] (hw : IsWeightedOver 𝒜 𝒰 𝒰' s s' p p')
    (h𝓐 : 𝓐.IsNonneg) (h𝓑 : 𝓑.IsNonneg) (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥)
    (𝓔 : DualBasis 𝓦.toGrModule) (h𝓔 : 𝓔.BoundedAbove) (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
    (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i)) (G : ∀ i, HomOver (𝓑' i) s hs s' hs' 𝓜 p p')
    (hGw : ∀ i, HasWeight (𝓦.tensor (𝓑' i)).gr (tensorWeight (𝓑' i) 𝓦.toGrModule 𝒰)
      (tensorWeight (𝓑' i) 𝓦'.toGrModule 𝒰') 0 (G i).F.F)
    (hG : ∀ z : GSym (𝓦.tensor 𝓑).gr, ∃ y : TMod 𝓑 𝓦'.toGrModule, ∀ i,
      bmap 𝓦'.toGrModule (φ i) y = (G i).F.F (bmapS 𝓦.toGrModule (φ i) z)) :
    ∃ F : HomOver 𝓑 s hs s' hs' 𝓜 p p',
      HasWeight (𝓦.tensor 𝓑).gr (tensorWeight 𝓑 𝓦.toGrModule 𝒰) (tensorWeight 𝓑 𝓦'.toGrModule 𝒰') 0
        F.F.F ∧
      ∀ i z, (G i).F.F (bmapS 𝓦.toGrModule (φ i) z) = bmap 𝓦'.toGrModule (φ i) (F.F.F z) := by
  obtain ⟨F₁, hF₁⟩ := HomOver.exists_lift h𝓐 h𝓑 h𝓑' 𝓔 h𝓔 hℓ hp hp' hp'' h𝓝 φ G hG
  obtain ⟨S, _, _, _, _, ⟨R⟩⟩ := exists_relQuotient 𝓦'.toGrModule 𝓜.toGrModule p' hp'.map_mem φ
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
  let P : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid sS.toPreLInfAlgebroid :=
    hmk.toLInfHom.comp F₁.F
  have hP : ∀ c, P.F c = R.quo (F₁.F.F c) := LInfHom.toLInfHom_comp_F hmk F₁.F
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let V' : GrModule 𝓐 W' := 𝓦'.toGrModule
  have hφ : ∀ i (y : TMod 𝓑 V') D, bmap V' (φ i) (decompose (tensorWeight 𝓑 V' 𝒰') y D) =
      decompose (tensorWeight (𝓑' i) V' 𝒰') (bmap V' (φ i) y) D := fun i y D ↦
    map_decompose_of_homog (fun _ _ hy ↦ bmap_mem_tensorWeight (φ i) hy) y D
  have hwP : IsWeightedLift (tensorCoeffWeight 𝓐 𝓑 𝒜) (tensorWeight 𝓑 V 𝒰) (tensorWeight 𝓑 V' 𝒰')
      (s.tensor 𝓑 hs) (s'.tensor 𝓑 hs') R.quo P.F :=
    { span := tensorCoeffWeight_span hw.span
      source := hw.source.tensor
      target := hw.target.tensor
      source_q := hw.source_q.tensor hw.source
      target_q := hw.target_q.tensor hw.target
      ker := fun x hx D ↦ R.quo_eq_zero _
        (lmap_decompose_eq_zero hw.ker (by rw [← R.pr₀_quo, hx, map_zero]) D) fun i ↦ by
          refine (hφ i x D).trans ?_
          rw [← R.pr_quo, hx, map_zero, decompose_zero]
          rfl
      lift := fun D c hc ↦ by
        refine ⟨decompose (tensorWeight 𝓑 V' 𝒰') (F₁.F.F c) D, SetLike.coe_mem _, ?_⟩
        rw [hP]
        refine R.eq_of_pr ?_ fun i ↦ ?_
        · obtain ⟨y, hy, e⟩ := exists_lmap_eq (𝓦 := V) (𝓦' := V') (𝓜 := 𝓜.toGrModule) hw.lift
            (letter_mem_of_mem_wordWeight hc)
          have zero := lmap_decompose_eq_zero (𝓦' := V') (𝓜 := 𝓜.toGrModule) hw.ker
            (y := F₁.F.F c - y) (by rw [map_sub, F₁.comp_eq, e, sub_self]) D
          rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, map_sub,
            decompose_of_mem_same _ hy, sub_eq_zero] at zero
          rw [R.pr₀_quo, R.pr₀_quo, F₁.comp_eq, ← e]
          exact zero
        · rw [R.pr_quo, R.pr_quo]
          refine (hφ i _ D).trans ?_
          have hD := hGw i D _ (bmapS_mem_wordWeight (φ i) hc)
          rw [add_zero, hF₁] at hD
          exact decompose_of_mem_same _ hD }
  obtain ⟨F, hF, hFw⟩ := hwP.exists_lift (h𝓑.tensor h𝓐) (𝓔.tensor 𝓑) h𝓔 (s.tensor_spec 𝓑 hs).1
    (s'.tensor_spec 𝓑 hs').1 hmk R.surjective h𝓝'
  refine ⟨⟨F, fun z ↦ ?_⟩, hFw, fun i z ↦ ?_⟩
  · rw [← R.pr₀_quo, hF, hP, R.pr₀_quo, F₁.comp_eq]
  · rw [← R.pr_quo, hF, hP, R.pr_quo, hF₁]

end Over

end Resolution
