module

public import HolFol.AdaptedBaseChange
public import HolFol.Dolbeault

/-!
# Holomorphic models on an open set

Let `U` be a Stein open set, `O` the algebra of holomorphic functions on `U`, `𝓐'` the algebra of
forms on `U` over the algebra `A₀'` of smooth functions, and `F` the Lie algebroid over `O` of the
sections of the foliation on `U`, with its action `θ` on `𝓐'` by Lie derivatives.

**The Dolbeault realization.** Let `𝓗` be a complex over `O` with an `L∞`-algebroid on `𝓗[1]`. Let
`ρ` be a linear map from `𝓗` to a Lie algebroid over `O` which acts on `𝓐'`, for example `F` or the
holomorphic vector fields, such that `ρ[1]` is a strict morphism. Then `𝓐' ⊗ 𝓗` has a unique
`L∞`-algebroid which extends the brackets of `𝓗` and for which `1 ⊗ ρ` is a strict morphism
(`HolFol.existsUnique_dolbeault`). If `𝓗 → F` is a finite projective resolution which stays exact
after the tensor product with `A₀'`, then `𝓐' ⊗ 𝓗 → 𝓐' ⊗ F` is an adapted resolution
(`HolFol.exists_dolbeault_realization`). This is the algebraic form of Proposition
`prop:holomorphic-dolbeault-realization`. In the paper the condition on `ρ` is that the anchor of
`𝓗` is the anchor of the Lie algebroid composed with `ρ`. If the anchor of the Lie algebroid is
injective and `𝓗` has no elements of positive degree, then `ρ[1]` is a strict morphism
(`HolFol.DGLieAlgebroid.IsShift.isStrictHom_of_anchor`).

**The comparison.** `HolFol.isContractibleKan_local_comparisons` is the algebraic form of Corollary
`cor:local-comparison`, which is item (4) of the main theorem of the paper. The other data are the
algebra `𝓐` of global forms over `A₀`, the restriction `φ : 𝓐 → 𝓐'`, and a global adapted resolution
`p : 𝓔 → 𝓛` with an `L∞`-algebroid on `𝓔[1]` for which `p[1]` is strict. The restriction of `𝓛` to
`U` is `𝓐' ⊗ F`. We assume that the augmented complexes of both resolutions stay exact after the
tensor product with `A₀'`. Then `𝓐' ⊗ 𝓗` and the restriction `𝓔'` of `𝓔` to `U` are enhanced adapted
resolutions of `𝓐' ⊗ F`, and the space of comparisons between them is contractible.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section StrictAnchor

variable {k O H F : Type*} [CommRing k] [CommRing O] [Algebra k O]
variable [AddCommGroup H] [Module k H] [Module O H] [IsScalarTower k O H]
variable [AddCommGroup F] [Module k F] [Module O F] [IsScalarTower k O F]

omit [IsScalarTower k O H] in
/-- Over an algebra in degree zero, an `L∞`-algebroid on `𝓗[1]` has no higher anchors if `𝓗` has no
elements of positive degree, because the values of these anchors have negative degree. -/
theorem LInfAlgebroid.strictAnchor_of_nonpos {𝓗 : DGModule (Cdga.ofComm k O) H}
    (h𝓗 : ∀ i > 0, 𝓗.gr i = ⊥) (m : LInfAlgebroid 𝓗.shift.toGrModule) : m.StrictAnchor := by
  have h𝒲 : ∀ i, -1 < i → ∀ x ∈ 𝓗.shift.gr i, x = 0 := fun i hi x hx ↦ by
    obtain ⟨x, rfl⟩ := (shift _ H).surjective x
    have h := 𝓗.shift_mem.1 hx
    rw [h𝓗 _ (by lia), Submodule.mem_bot] at h
    rw [h, map_zero]
  -- every word is a sum of words of degree at most zero
  have key : ∀ c, c ∈ Submodule.span k {c | ∃ i ≤ 0, c ∈ GSym.gr 𝓗.shift.gr i} := fun c ↦ by
    induction c using GSym.induction with
    | one => exact Submodule.subset_span ⟨0, le_rfl, one_mem_wt _⟩
    | add c c' hc hc' => exact add_mem hc hc'
    | smul r c hc => exact Submodule.smul_mem _ r hc
    | mul i x hx c hc =>
      rcases lt_or_ge (-1) i with hi | hi
      · rw [h𝒲 i hi x hx, map_zero, zero_mul]
        exact zero_mem _
      · induction hc using Submodule.span_induction with
        | mem c hc =>
          obtain ⟨j, hj, hc⟩ := hc
          exact Submodule.subset_span ⟨i + j, by lia, ι_mul_mem_gr hx hc⟩
        | zero => rw [mul_zero]; exact zero_mem _
        | add c c' _ _ hc hc' => rw [mul_add]; exact add_mem hc hc'
        | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
  intro f x y c
  induction x using Decomposition.inductionOn 𝓗.shift.gr with
  | zero => rw [map_zero, zero_mul, map_zero]
  | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_zero]
  | @homogeneous i x =>
    induction y using Decomposition.inductionOn 𝓗.shift.gr with
    | zero => rw [map_zero, zero_mul, mul_zero, map_zero]
    | add y y' hy hy' => rw [map_add, add_mul, mul_add, map_add, hy, hy', add_zero]
    | @homogeneous j y =>
      rcases lt_or_ge (-1) i with hi | hi
      · rw [h𝒲 i hi x x.2, map_zero, zero_mul, map_zero]
      rcases lt_or_ge (-1) j with hj | hj
      · rw [h𝒲 j hj y y.2, map_zero, zero_mul, mul_zero, map_zero]
      induction key c using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨l, hl, hc⟩ := hc
        exact (Cdga.mem_ofComm_gr.1 (m.isHomog_Q (Cdga.mem_ofComm_gr.2 (.inl rfl)) _ _
          (ι_mul_mem_gr x.2 (ι_mul_mem_gr y.2 hc)))).resolve_left (by lia)
      | zero => rw [mul_zero, mul_zero, map_zero]
      | add c c' _ _ hc hc' => rw [mul_add, mul_add, map_add, hc, hc', add_zero]
      | smul r c _ hc => rw [mul_smul_comm, mul_smul_comm, map_smul, hc, smul_zero]

/-- **The augmentation of a holomorphic model is strict.** Let `Φ` be a Lie algebroid over `O` with
injective anchor, and let `m` be an `L∞`-algebroid on `𝓗[1]`, where `𝓗` has no elements of positive
degree. If the anchor of `m` is the anchor of `Φ` composed with `ρ : 𝓗 → F`, then `ρ[1]` is a strict
morphism. In the paper this is a part of the proof of Proposition
`prop:holomorphic-dolbeault-realization`. -/
theorem DGLieAlgebroid.IsShift.isStrictHom_of_anchor
    {Φ : DGLieAlgebroid (DGModule.ofModule k O F)}
    {ℓF : LInfAlgebroid (DGModule.ofModule k O F).shift.toGrModule} (hℓF : Φ.IsShift ℓF)
    (hinj : Function.Injective Φ.anchor) {𝓗 : DGModule (Cdga.ofComm k O) H}
    (h𝓗 : ∀ i > 0, 𝓗.gr i = ⊥) {m : LInfAlgebroid 𝓗.shift.toGrModule} {ρ : H →ₗ[O] F}
    (hQ : ∀ x f, m.Q f (ι 𝓗.shift.gr (shift _ H x)) = Φ.anchor (ρ x) f) :
    IsStrictHom m.toPreLInfAlgebroid ℓF.toPreLInfAlgebroid (shiftHom _ ρ) := by
  refine hℓF.isStrictHom_of_injective_anchor hinj (m.strictAnchor_of_nonpos h𝓗) (fun i x hx ↦ ?_)
    fun i j x _ f hf ↦ ?_
  · by_cases hi : i = 0
    · exact mem_concGr.2 (.inl hi)
    · refine mem_concGr.2 (.inr (hinj (LinearMap.ext fun f ↦ ?_)))
      have hx' : shift _ H x ∈ 𝓗.shift.gr (i - 1) := 𝓗.shift_mem.2 (by rwa [sub_add_cancel])
      rw [← hQ, map_zero, LinearMap.zero_apply]
      exact (Cdga.mem_ofComm_gr.1 (m.isHomog_Q (Cdga.mem_ofComm_gr.2 (.inl rfl)) _ _
        (ι_mem_gr hx'))).resolve_left (by lia)
  · rw [hQ]
    rcases Cdga.mem_ofComm_gr.1 hf with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
    · rw [map_zero, smul_zero]

end StrictAnchor

section Realization

variable {k O F H A' : Type*} [CommRing k] [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'}
variable [CommRing O] [Algebra k O] [Algebra O A'] [IsScalarTower k O A']
variable [AddCommGroup F] [Module k F] [Module O F] [IsScalarTower k O F]
variable [AddCommGroup H] [Module k H] [Module O H] [IsScalarTower k O H]

/-- **The Dolbeault realization of a holomorphic `L∞`-algebroid** (the algebraic form of Proposition
`prop:holomorphic-dolbeault-realization`). Let `Φ` be a Lie algebroid over `O` which acts on `𝓐'`,
for example the holomorphic vector fields. Let `m` be an `L∞`-algebroid on `𝓗[1]` with a strict
morphism `ρ[1]` to `Φ`; its anchor is then the one of `Φ` composed with `ρ`. There is a unique
`L∞`-algebroid on `(𝓐' ⊗ 𝓗)[1]` whose unary bracket is the differential, whose brackets restrict to
those of `m`, and for which `1 ⊗ ρ` is a strict morphism to `𝓐' ⊗ F`. -/
theorem existsUnique_dolbeault (hO : 𝓐'.IsClosedBase O)
    {Φ : DGLieAlgebroid (DGModule.ofModule k O F)} (θ : Φ.FormAction 𝓐')
    {ℓF : LInfAlgebroid (DGModule.ofModule k O F).shift.toGrModule} (hℓF : Φ.IsShift ℓF)
    {ℓ' : LInfAlgebroid ((DGModule.ofModule k O F).dolbeault hO).shift.toGrModule}
    (hℓ' : (Φ.dolbeault hO θ).IsShift ℓ') {𝓗 : DGModule (Cdga.ofComm k O) H}
    {m : LInfAlgebroid 𝓗.shift.toGrModule} (hm : ∀ x, m.q (ι 𝓗.shift.gr x) = 𝓗.shift.d x)
    {ρ : H →ₗ[O] F}
    (hρ : IsStrictHom m.toPreLInfAlgebroid ℓF.toPreLInfAlgebroid (shiftHom _ ρ)) :
    ∃! m' : LInfAlgebroid (𝓗.dolbeault hO).shift.toGrModule,
      (∀ x, m'.q (ι _ x) = (𝓗.dolbeault hO).shift.d x) ∧
      IsStrictHom m'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom 𝓐' (ρ.baseChange A')) ∧
      IsStrictHomOver hO.hom m.toPreLInfAlgebroid m'.toPreLInfAlgebroid
        (shiftLin _ 𝓐' (dolbeaultInc k A' H)) := by
  have hj := 𝓗.isBaseChange_dolbeault hO
  have hg := (hℓF.isStrictHomOver hℓ' ((DGModule.ofModule k O F).isBaseChange_dolbeault hO
    ).toIsSemilinear ((DGModule.ofModule k O F).dolbeaultInc_d hO) (Φ.dolbeaultInc_bracket hO θ)
    (Φ.dolbeaultInc_anchor hO θ)).comp_isStrictHom hρ
  obtain ⟨m', p, hp, hjm, hpm⟩ := LInfAlgebroid.exists_baseChange hj.shift m ℓ' hg
  obtain rfl : p = shiftHom 𝓐' (ρ.baseChange A') := hj.shift.linearMap_ext fun x ↦ by
    obtain ⟨x, rfl⟩ := (shift _ H).surjective x
    exact (hp _).trans (congrArg (shift 𝓐' _) (LinearMap.baseChange_tmul ..).symm)
  exact ⟨m', ⟨IsStrictHomOver.q_ι_eq_d hj.shift (shiftLin_d (𝓗.dolbeaultInc_d hO)) hm hjm, hpm,
    hjm⟩, fun m₁ ⟨_, hs, hj₁⟩ ↦
      LInfAlgebroid.baseChange_unique hj.shift (fun _ ↦ rfl) hj₁ hjm hs hpm⟩

variable {V₁ A₀' : Type*} [CommRing A₀'] [Algebra A₀' A'] [Algebra O A₀'] [IsScalarTower O A₀' A']
variable [AddCommGroup V₁] [Module O V₁]

/-- **The Dolbeault realization of a holomorphic resolution** (the algebraic form of the last part
of Proposition `prop:holomorphic-dolbeault-realization` and of a part of the proof of Corollary
`cor:local-comparison`). Let `𝓗 → F` be an adapted resolution over `O` with an `L∞`-algebroid `m` on
`𝓗[1]` for which it is strict. If the augmented complex stays exact after the tensor product with
`A₀'`, then `𝓐' ⊗ 𝓗` with the map `1 ⊗ p` is an adapted resolution of `𝓐' ⊗ F`. It has a unique
`L∞`-algebroid whose unary bracket is the differential, whose brackets restrict to those of `m`, and
for which `1 ⊗ p` is a strict morphism. -/
theorem exists_dolbeault_realization (h' : 𝓐'.IsFormAlgebra A₀') (hO : 𝓐'.IsClosedBase O)
    {Φ : DGLieAlgebroid (DGModule.ofModule k O F)} (θ : Φ.FormAction 𝓐')
    {ℓF : LInfAlgebroid (DGModule.ofModule k O F).shift.toGrModule} (hℓF : Φ.IsShift ℓF)
    {ℓ' : LInfAlgebroid ((DGModule.ofModule k O F).dolbeault hO).shift.toGrModule}
    (hℓ' : (Φ.dolbeault hO θ).IsShift ℓ')
    {𝓗 : DGModule (Cdga.ofComm k O) H}
    (S : AdaptedResolution O V₁ F 0 𝓗 (DGModule.ofModule k O F))
    (hS : Function.Exact (S.d₀.lTensor A₀') ((S.d₀.prod S.p₀).lTensor A₀'))
    {m : LInfAlgebroid 𝓗.shift.toGrModule} (hm : ∀ x, m.q (ι 𝓗.shift.gr x) = 𝓗.shift.d x)
    (hm' : IsStrictHom m.toPreLInfAlgebroid ℓF.toPreLInfAlgebroid (shiftHom _ S.p)) :
    ∃ S' : AdaptedResolution A₀' (A₀' ⊗[O] V₁) (A₀' ⊗[O] F) 0 (𝓗.dolbeault hO)
        ((DGModule.ofModule k O F).dolbeault hO),
      (∀ a x, S'.p (a ⊗ₜ x) = a ⊗ₜ S.p x) ∧
      ∃! m' : LInfAlgebroid (𝓗.dolbeault hO).shift.toGrModule,
        (∀ x, m'.q (ι _ x) = (𝓗.dolbeault hO).shift.d x) ∧
        IsStrictHom m'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom 𝓐' S'.p) ∧
        IsStrictHomOver hO.hom m.toPreLInfAlgebroid m'.toPreLInfAlgebroid
          (shiftLin _ 𝓐' (dolbeaultInc k A' H)) := by
  have hφ (r : O) : hO.hom.toAlgHom (algebraMap O O r) =
      algebraMap A₀' A' (algebraMap O A₀' r) :=
    IsScalarTower.algebraMap_apply O A₀' A' r
  obtain ⟨S', -, hp⟩ := S.exists_baseChange h' hφ hS (𝓗.isBaseChange_dolbeault hO)
    (𝓗.dolbeaultInc_d hO) ((DGModule.ofModule k O F).isBaseChange_dolbeault hO)
    ((DGModule.ofModule k O F).dolbeaultInc_d hO)
  have e : S'.p = S.p.baseChange A' := (𝓗.isBaseChange_dolbeault hO).linearMap_ext hp
  refine ⟨S', fun a x ↦ by rw [e, LinearMap.baseChange_tmul], ?_⟩
  rw [e]
  exact existsUnique_dolbeault hO θ hℓF hℓ' hm hm'

end Realization

universe u

section Comparison

variable {k O F H V₁ A A₀ E L V L₀ A' A₀' E' : Type u} [Field k] [CharZero k]
-- the forms on `U` and the functions on `U`
variable [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'} [CommRing A₀'] [Algebra k A₀'] [Algebra A₀' A']
  [IsScalarTower k A₀' A']
-- the holomorphic functions on `U`
variable [CommRing O] [Algebra k O] [Algebra O A'] [IsScalarTower k O A'] [Algebra O A₀']
  [IsScalarTower O A₀' A']
-- the foliation on `U` and the holomorphic model
variable [AddCommGroup F] [Module k F] [Module O F] [IsScalarTower k O F]
variable [AddCommGroup H] [Module k H] [Module O H] [IsScalarTower k O H]
variable [AddCommGroup V₁] [Module O V₁]
-- the global model
variable [Ring A] [Algebra k A] {𝓐 : Cdga k A} [CommRing A₀] [Algebra k A₀] [Algebra A₀ A]
  [IsScalarTower k A₀ A] [Algebra A₀ A₀']
variable [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E] [Module A₀ E]
  [IsScalarTower A₀ A E]
variable [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L] [Module A₀ L]
  [IsScalarTower A₀ A L]
variable [AddCommGroup V] [Module A₀ V] [AddCommGroup L₀] [Module A₀ L₀]
-- the restriction of the global model
variable [AddCommGroup E'] [Module k E'] [Module A' E'] [IsScalarTower k A' E'] [Module A₀' E']
  [IsScalarTower A₀' A' E']

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- **Comparison with a holomorphic model** (the algebraic form of Corollary
`cor:local-comparison`). For the data in the module docstring, whose augmented complexes stay
exact after the tensor product with `A₀'` (`hS` and `hR`), there are adapted resolutions
`p' : 𝓔' → 𝓐' ⊗ F` and `1 ⊗ S.p : 𝓐' ⊗ 𝓗 → 𝓐' ⊗ F`, where `S.p` is the resolution `𝓗 → F`. They
have `L∞`-algebroids `s'` and `m'` which are the base changes of the given ones and for which these
maps are strict morphisms. The simplicial set of `L∞`-morphisms over `𝓐' ⊗ F` from `m'` to `s'`
is a contractible Kan complex. In particular there is such a morphism, and the first component of
each of them is a quasi-isomorphism. For the morphisms from `s'` to `m'` the same follows from
`HolFol.isContractibleKan_adapted_comparisons` and `HolFol.exists_adapted_comparison`. -/
theorem isContractibleKan_local_comparisons (h' : 𝓐'.IsFormAlgebra A₀')
    -- the foliation on `U`
    (hO : 𝓐'.IsClosedBase O) {Φ : DGLieAlgebroid (DGModule.ofModule k O F)}
    (θ : Φ.FormAction 𝓐') {ℓF : LInfAlgebroid (DGModule.ofModule k O F).shift.toGrModule}
    (hℓF : Φ.IsShift ℓF)
    {ℓ' : LInfAlgebroid ((DGModule.ofModule k O F).dolbeault hO).shift.toGrModule}
    (hℓ' : (Φ.dolbeault hO θ).IsShift ℓ')
    -- the holomorphic model
    {𝓗 : DGModule (Cdga.ofComm k O) H}
    (S : AdaptedResolution O V₁ F 0 𝓗 (DGModule.ofModule k O F))
    (hS : Function.Exact (S.d₀.lTensor A₀') ((S.d₀.prod S.p₀).lTensor A₀'))
    {m : LInfAlgebroid 𝓗.shift.toGrModule} (hm : ∀ x, m.q (ι 𝓗.shift.gr x) = 𝓗.shift.d x)
    (hm' : IsStrictHom m.toPreLInfAlgebroid ℓF.toPreLInfAlgebroid (shiftHom _ S.p))
    -- the global model
    {𝓔 : DGModule 𝓐 E} {𝓛 : DGModule 𝓐 L} (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛)
    {Λ : DGLieAlgebroid 𝓛} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule} (hℓ : Λ.IsShift ℓ)
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : ∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R.p))
    -- the restriction to `U`
    {φ : CdgaHom 𝓐 𝓐'}
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    (hR : Function.Exact (R.d₀.lTensor A₀') ((R.d₀.prod R.p₀).lTensor A₀'))
    {i : L →ₗ[k] A' ⊗[O] F}
    (hi : IsBaseChange φ 𝓛.toGrModule ((DGModule.ofModule k O F).dolbeault hO).toGrModule i)
    (hid : ∀ x, i (𝓛.d x) = ((DGModule.ofModule k O F).dolbeault hO).d (i x))
    (hib : ∀ x y, i (Λ.bracket x y) = (Φ.dolbeault hO θ).bracket (i x) (i y))
    (hia : ∀ x a, φ.toAlgHom (Λ.anchor x a) = (Φ.dolbeault hO θ).anchor (i x) (φ.toAlgHom a))
    {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsBaseChange φ 𝓔.toGrModule 𝓔'.toGrModule j)
    (hjd : ∀ x, j (𝓔.d x) = 𝓔'.d (j x)) :
    ∃ (R' : AdaptedResolution A₀' (A₀' ⊗[A₀] V) (A₀' ⊗[A₀] L₀) 0 𝓔'
        ((DGModule.ofModule k O F).dolbeault hO))
      (S' : AdaptedResolution A₀' (A₀' ⊗[O] V₁) (A₀' ⊗[O] F) 0 (𝓗.dolbeault hO)
        ((DGModule.ofModule k O F).dolbeault hO))
      (s' : LInfAlgebroid 𝓔'.shift.toGrModule)
      (m' : LInfAlgebroid (𝓗.dolbeault hO).shift.toGrModule)
      (hs' : ∀ x, s'.q (ι _ x) = 𝓔'.shift.d x)
      (hm₁ : ∀ x, m'.q (ι _ x) = (𝓗.dolbeault hO).shift.d x)
      (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom 𝓐' R'.p))
      (hm₂ : IsStrictHom m'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom 𝓐' S'.p)),
      (∀ x, R'.p (j x) = i (R.p x)) ∧ (∀ a x, S'.p (a ⊗ₜ x) = a ⊗ₜ S.p x) ∧
      IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid (shiftLin 𝓐 𝓐' j) ∧
      IsStrictHomOver hO.hom m.toPreLInfAlgebroid m'.toPreLInfAlgebroid
        (shiftLin _ 𝓐' (dolbeaultInc k A' H)) ∧
      IsContractibleKan (homSSet hm₁ hs' hm₂ hp') ∧
      (∃ G : LInfHom m'.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
        ∀ c, shiftHom 𝓐' R'.p (G.F c) = shiftHom 𝓐' S'.p (letter _ c)) ∧
      ∀ G : LInfHom m'.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
        (∀ c, shiftHom 𝓐' R'.p (G.F c) = shiftHom 𝓐' S'.p (letter _ c)) →
          IsQuasiIso (𝓗.dolbeault hO).shift 𝓔'.shift (G.F ∘ₗ ι _) := by
  obtain ⟨S', hS', m', ⟨hm₁, hm₂, hm₃⟩, -⟩ :=
    exists_dolbeault_realization h' hO θ hℓF hℓ' S hS hm hm'
  obtain ⟨R', s', -, hR', hs', hp', hj'⟩ :=
    R.exists_enhanced_baseChange h' hφ hR hℓ hs hp hℓ' hi hid hib hia hj hjd
  exact ⟨R', S', s', m', hs', hm₁, hp', hm₂, hR', hS', hj', hm₃,
    isContractibleKan_adapted_comparisons h' hℓ' S' R' hm₁ hs' hm₂ hp',
    exists_adapted_comparison h' S' R' hm₁ hs' hm₂ hp'⟩

end Comparison

end HolFol
