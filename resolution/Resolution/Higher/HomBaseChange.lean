module

public import HolFol.BaseChange
public import HolFol.Composition
public import HolFol.Concentrated
public import HolFol.InjectiveAnchor
public import Resolution.Higher.Lifting

/-!
# Extension of scalars for `L∞`-morphisms

Let `φ : 𝓐 → 𝓐'` be a homomorphism of dg algebras, and let `𝓦'` be the base change of a graded
module `𝓦` along `φ`. Multilinear maps on `𝓦` with values in a module over `𝓐'` extend in a unique
way to `𝓦'` (`exists_isLin_of_isBaseChange`, `eq_of_isBaseChange`). It follows that an `L∞`-morphism
between two `L∞`-algebroids over `𝓐` extends in a unique way to the extensions of these algebroids
to `𝓐'`, if the anchors over `𝓐'` correspond to each other (`existsUnique_hom_of_isBaseChange`).
This is the case if the algebroids have strict morphisms to an `L∞`-algebroid in which an element
with zero anchor is zero (`existsUnique_hom_over`).

Conversely, let `φ` and the map of the targets be injective. Then an `L∞`-morphism over `𝓐'` whose
values on the words of `𝓦` come from the target over `𝓐` is the extension of an `L∞`-morphism over
`𝓐` (`exists_hom_restrict`).

If the modules over `𝓐` have weights, then the modules over `𝓐'` contain the images of the elements
of given weight. The extension of a map of weight `e` has the weight `e` for these images
(`HasWeight.of_extends`), and the converse holds if the map of the targets is injective
(`HasWeight.restrict`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### Multilinear maps -/

section Multilinear

variable {k A A' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
  {N : Type*} [AddCommGroup N] [Module k N] [Module A' N] [IsScalarTower k A' N]
  {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {j : W →ₗ[k] W'} {𝒩 : ℤ → Submodule k N}
  {f : GSym 𝓦.gr →ₗ[k] N}

omit [IsScalarTower k A' N] in
/-- Two multilinear maps on a base change are equal if they agree on the words of the original
module. -/
theorem eq_of_isBaseChange (hj : IsBaseChange φ 𝓦 𝓦' j) {m : ℤ} {g g' : GSym 𝓦'.gr →ₗ[k] N}
    (hg : IsLin 𝓦' m g) (hg' : IsLin 𝓦' m g')
    (h : ∀ c, g (GSym.map j hj.map_mem c) = g' (GSym.map j hj.map_mem c)) : g = g' := by
  have hs : IsLin 𝓦' m (g - g') := fun i a ha x c ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hg ha, hg' ha, smul_sub, smul_sub]
  exact sub_eq_zero.1 <| hs.eq_zero_of_generators hj.surjective hj.map_mem fun c ↦
    sub_eq_zero.2 (h c)

/-- A map on the words of `𝓦` extends to a map on the words of `𝓐' ⊗ 𝓦` that is multilinear over
`𝓐'`, where the tensor product is over `k`. -/
private theorem exists_isLin_freeModule
    (h𝒩 : ∀ {i l a x}, a ∈ 𝓐'.gr i → x ∈ 𝒩 l → a • x ∈ 𝒩 (i + l))
    (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 0 f) :
    ∃ g : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] N, IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) 𝒩 0 g ∧
      (∀ c, g (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = f c) ∧
      IsLin (freeModule 𝓐' 𝓦) 0 g := by
  let 𝓦₀ : GrModule (Cdga.ofComm k k) W :=
    { gr := 𝓦.gr
      decomposition := 𝓦.decomposition
      smul_mem := fun {i j a x} ha hx ↦ by
        rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
        · rw [zero_add]; exact Submodule.smul_mem _ a hx
        · rw [zero_smul]; exact zero_mem _ }
  let ρ : A' →ₗ[k] Module.End k N := (Algebra.lsmul k k N).toLinearMap
  have hρ : ∀ b y, ρ b y = b • y := fun _ _ ↦ rfl
  let g : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] N := ParamExt.parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) ρ 0 f
  have hg : ∀ {i b}, b ∈ 𝓐'.gr i → ∀ x c, g (ι (freeModule 𝓐' 𝓦).gr (b ⊗ₜ x) * c) =
      (0 * i).negOnePow • b • g (ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ x) * c) := fun hb x c ↦
    ParamExt.parLin_parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ)
      (fun b b' ↦ LinearMap.ext fun y ↦ mul_smul b b' y) 0 f hb x c
  refine ⟨g, ?_, ?_, ?_⟩
  · exact ParamExt.isHomog_parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ) (𝒩 := 𝒩)
      (fun hb hx ↦ h𝒩 hb hx) hf
  · exact fun c ↦ ParamExt.parExt_incS (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ)
      (LinearMap.ext fun y ↦ one_smul A' y) 0 f c
  · intro i a ha y c
    refine LinearMap.congr_fun (f := g ∘ₗ (mulι (𝒲 := (freeModule 𝓐' 𝓦).gr)).flip c ∘ₗ
        (Algebra.lsmul k k (A' ⊗[k] W)).toLinearMap a)
      (g := (0 * i).negOnePow • (ρ a ∘ₗ g ∘ₗ (mulι (𝒲 := (freeModule 𝓐' 𝓦).gr)).flip c))
      (tmul_ext_of_mem (𝒳 := 𝓐'.gr) (𝒴 := 𝓦.gr) fun s t b hb x hx ↦ ?_) y
    change g (ι (freeModule 𝓐' 𝓦).gr (a • b ⊗ₜ x) * c) =
      (0 * i).negOnePow • a • g (ι (freeModule 𝓐' 𝓦).gr (b ⊗ₜ x) * c)
    rw [TensorProduct.smul_tmul', smul_eq_mul, hg (SetLike.mul_mem_graded ha hb), hg hb]
    simp only [zero_mul, Int.negOnePow_zero, one_smul, mul_smul]

omit [IsScalarTower k A' N] in
/-- Let `f` be semilinear over `φ`. The extension of `f` to the words of `𝓐' ⊗ 𝓦` vanishes on the
words with a letter in the kernel of the projection to the base change. -/
private theorem eq_zero_of_actMap_eq_zero (hj : IsBaseChange φ 𝓦 𝓦' j)
    (hf : ∀ a x c, f (ι 𝓦.gr (a • x) * c) = φ.toAlgHom a • f (ι 𝓦.gr x * c))
    {g : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] N}
    (hg : ∀ c, g (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = f c)
    (hg' : IsLin (freeModule 𝓐' 𝓦) 0 g) {n : A' ⊗[k] W} (hn : actMap A' j n = 0)
    (c : GSym (freeModule 𝓐' 𝓦).gr) : g (ι (freeModule 𝓐' 𝓦).gr n * c) = 0 := by
  have tmul (b : A') (x : W) (c) : g (ι (freeModule 𝓐' 𝓦).gr (b ⊗ₜ x) * c) =
      b • g (ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ x) * c) := by
    rw [← hg'.map_smul_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- the action of `𝓐` on the first letter
  have h₀ (a : A) (x : W) (c) : g (ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ (a • x)) * c) =
      φ.toAlgHom a • g (ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ x) * c) := by
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp
    | add a b ha hb => simp only [add_smul, tmul_add, map_add, add_mul, ha, hb]
    | @homogeneous i a =>
      induction x using Decomposition.inductionOn 𝓦.gr with
      | zero => simp
      | add x y hx hy => simp only [smul_add, tmul_add, map_add, add_mul, hx, hy]
      | @homogeneous l x =>
        have hm : φ.toAlgHom a ⊗ₜ (x : W) - 1 ⊗ₜ ((a : A) • (x : W)) ∈
            (freeModule 𝓐' 𝓦).gr (i + l) :=
          sub_mem (tmul_mem_freeModule (φ.map_mem a.2) x.2)
            (one_tmul_mem_freeModule _ _ (𝓦.smul_mem a.2 x.2))
        have key := (hg'.curry hm).eq_zero_of_generators actMap_mk_surjective
          one_tmul_mem_freeModule fun d ↦ by
            have e (y : W) := hg (ι 𝓦.gr y * d)
            simp only [GSym.map_ι_mul, TensorProduct.mk_apply] at e
            rw [GSym.curry_apply, map_sub, sub_mul, map_sub, tmul, e, e, hf, sub_self]
        have h := LinearMap.congr_fun key c
        rw [GSym.curry_apply, map_sub, sub_mul, map_sub, tmul, LinearMap.zero_apply] at h
        exact (sub_eq_zero.1 h).symm
  -- the relations of the base change
  have h : Submodule.span k {z | ∃ a' a x, z = (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)} ≤
      LinearMap.ker (GSym.curry g) := Submodule.span_le.2 fun z hz ↦ by
    obtain ⟨a', a, x, rfl⟩ := hz
    refine LinearMap.ext fun c ↦ ?_
    rw [GSym.curry_apply, map_sub, sub_mul, map_sub, tmul, tmul a', h₀, mul_smul, sub_self,
      LinearMap.zero_apply]
  exact LinearMap.congr_fun (h (hj.ker_le hn)) c

/-- **Extension of multilinear maps.** Let `𝓦'` be the base change of `𝓦` along `φ`. Every map of
degree zero on the words of `𝓦` with values in a module over `𝓐'` that is semilinear over `φ` in
each letter extends to a multilinear map on the words of `𝓦'`. -/
theorem exists_isLin_of_isBaseChange (hj : IsBaseChange φ 𝓦 𝓦' j)
    (h𝒩 : ∀ {i l a x}, a ∈ 𝓐'.gr i → x ∈ 𝒩 l → a • x ∈ 𝒩 (i + l))
    (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 0 f)
    (hf' : ∀ a x c, f (ι 𝓦.gr (a • x) * c) = φ.toAlgHom a • f (ι 𝓦.gr x * c)) :
    ∃ g : GSym 𝓦'.gr →ₗ[k] N, IsHomog (GSym.gr 𝓦'.gr) 𝒩 0 g ∧ IsLin 𝓦' 0 g ∧
      ∀ c, g (GSym.map j hj.map_mem c) = f c := by
  obtain ⟨r, hr, hr', hr''⟩ := exists_isLin_freeModule (𝓐' := 𝓐') h𝒩 hf
  let R := GSym.map ((actLin A' j).restrictScalars k) (actLin_mem (𝓦 := 𝓦) hj.map_mem)
  have hR : Function.Surjective R := GSym.map_surjective_of_gr _ hj.exists_mem_gr
  have hR0 : ∀ i, ∀ c ∈ GSym.gr (freeModule 𝓐' 𝓦).gr i, R c ∈ GSym.gr 𝓦'.gr i :=
    fun i c hc ↦ map_mem_wt _ _ _ hc
  obtain ⟨g, hg⟩ := GSym.exists_factor_map (actLin_mem (𝓦 := 𝓦) hj.map_mem) hj.exists_mem_gr
    (f := r) fun n hn c ↦ eq_zero_of_actMap_eq_zero hj hf' hr' hr'' hn c
  change ∀ c, g (R c) = r c at hg
  refine ⟨g, fun i c hc ↦ ?_, fun i a ha x c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := hR c
    have e := map_decompose_of_homog hR0 d i
    rw [decompose_of_mem_same _ hc] at e
    rw [← e, hg]
    exact hr i _ (decompose (GSym.gr (freeModule 𝓐' 𝓦).gr) d i).2
  · obtain ⟨d, rfl⟩ := hR c
    obtain ⟨u, rfl⟩ := hj.surjective x
    have hRι (u) : R (ι (freeModule 𝓐' 𝓦).gr u * d) = ι 𝓦'.gr (actMap A' j u) * R d :=
      GSym.map_ι_mul _ _ u d
    rw [← extMap_smul, ← hRι, ← hRι, hg, hg, hr'' ha]
  · rw [← hr' c, ← hg]
    exact congrArg g (GSym.map_map_of_eq one_tmul_mem_freeModule (actLin_mem (𝓦 := 𝓦) hj.map_mem)
      hj.map_mem (fun x ↦ one_smul A' (j x)) c).symm

end Multilinear

/-! ### Morphisms -/

section Morphisms

variable {k A A' : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module A' M'] [IsScalarTower k A' M']
  {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {𝓜 : GrModule 𝓐 M} {𝓜' : GrModule 𝓐' M'}
  {j : W →ₗ[k] W'} {i : M →ₗ[k] M'}

omit [IsScalarTower k A' W'] [IsScalarTower k A' M'] in
/-- If the system of maps `F'` extends the system `F`, then the same holds for the maps of
coalgebras. -/
theorem expo_map_of_extends {F : GSym 𝓦.gr →ₗ[k] M} {F' : GSym 𝓦'.gr →ₗ[k] M'}
    (hF : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F) (hF1 : F 1 = 0)
    (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l) (hi : ∀ l, ∀ x ∈ 𝓜.gr l, i x ∈ 𝓜'.gr l)
    (h : ∀ c, F' (GSym.map j hj c) = i (F c)) (c : GSym 𝓦.gr) :
    expo (ℳ := 𝓜'.gr) F' (GSym.map j hj c) = GSym.map i hi (expo (ℳ := 𝓜.gr) F c) := by
  rw [expo_map hj, map_expo hF hF1 i hi]
  exact congrArg (fun f ↦ expo (ℳ := 𝓜'.gr) f c) (LinearMap.ext h)

variable {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'} {t : LInfAlgebroid 𝓜} {t' : LInfAlgebroid 𝓜'}

/-- **Extension of scalars for `L∞`-morphisms.** Let `𝓦'` be the base change of `𝓦` along `φ`. Let
`j` and `i` be strict morphisms over `φ` from `s` and `t` to `s'` and `t'`. Let `Φ` be an
`L∞`-morphism from `s` to `t` for which the anchors of `s'` and `t'` correspond to each other on
the words of `𝓦`. Then `Φ` extends in exactly one way to an `L∞`-morphism from `s'` to `t'`. -/
theorem existsUnique_hom_of_isBaseChange (hj : IsBaseChange φ 𝓦 𝓦' j)
    (hs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (ht : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid)
    (hQ : ∀ a c, s'.Q a (GSym.map j hj.map_mem c) =
      t'.Q a (GSym.map i ht.map_mem (expo (ℳ := 𝓜.gr) Φ.F c))) :
    ∃! Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid,
      ∀ c, Φ'.F (GSym.map j hj.map_mem c) = i (Φ.F c) := by
  obtain ⟨F, hF, hF', hFj⟩ := exists_isLin_of_isBaseChange (f := i ∘ₗ Φ.F) hj 𝓜'.smul_mem
    (fun l c hc ↦ ht.map_mem _ _ (Φ.isHomog_F l c hc)) fun a x c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Φ.isLin_F.map_smul_mul, ht.map_smul]
  have hF1 : F 1 = 0 := by rw [← map_one (GSym.map j hj.map_mem), hFj, LinearMap.comp_apply,
    Φ.F_one, map_zero]
  have hE := expo_map_of_extends Φ.isHomog_F Φ.F_one hj.map_mem ht.map_mem hFj
  have hQ' (a : A') (c) : s'.Q a c = t'.Q a (expo (ℳ := 𝓜'.gr) F c) := by
    induction a using Decomposition.inductionOn 𝓐'.gr with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous l a =>
      refine LinearMap.congr_fun (eq_of_isBaseChange hj (s'.isLin_Q a.2)
        ((t'.isLin_Q a.2).comp_expo hF hF1 hF') fun c ↦ ?_) c
      rw [LinearMap.comp_apply, hE, hQ]
  have hD : defect s' t' F = 0 := (isLin_defect s' t' hF hF1 hF' hQ').eq_zero_of_generators
    hj.surjective hj.map_mem fun c ↦ by
      rw [defect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hE, ← ht.map_q,
        Φ.map_q, ← map_coder j hj.map_mem hs.map_q, hFj, LinearMap.comp_apply, sub_self]
  exact ⟨⟨F, hF1, hF, hF', fun c ↦ sub_eq_zero.1 (LinearMap.congr_fun hD c), hQ'⟩, hFj,
    fun Ψ hΨ ↦ LInfHom.ext (eq_of_isBaseChange hj Ψ.isLin_F hF' fun c ↦ (hΨ c).trans (hFj c).symm)⟩

omit [IsScalarTower k A' W'] [IsScalarTower k A' M'] in
/-- **Restriction of `L∞`-morphisms.** Let `j` and `i` be strict morphisms over an injective `φ`
from `s` and `t` to `s'` and `t'`, and let `i` be injective. Let `Φ'` be an `L∞`-morphism from `s'`
to `t'` whose values on the words of `𝓦` lie in the image of `i`. Then `Φ'` is the extension of an
`L∞`-morphism from `s` to `t`. -/
theorem exists_hom_restrict (hφ : Function.Injective φ.toAlgHom) (hi : Function.Injective i)
    (hs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (ht : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid)
    (range : ∀ c, Φ'.F (GSym.map j hs.map_mem c) ∈ LinearMap.range i) :
    ∃ Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid,
      ∀ c, Φ'.F (GSym.map j hs.map_mem c) = i (Φ.F c) := by
  let e := LinearEquiv.ofInjective i hi
  let F : GSym 𝓦.gr →ₗ[k] M := e.symm.toLinearMap ∘ₗ
    (Φ'.F ∘ₗ (GSym.map j hs.map_mem).toLinearMap).codRestrict (LinearMap.range i) range
  have hF (c) : Φ'.F (GSym.map j hs.map_mem c) = i (F c) :=
    (congrArg Subtype.val (e.apply_symm_apply ⟨_, range c⟩)).symm
  have hF1 : F 1 = 0 := hi (by rw [← hF, map_one, Φ'.F_one, map_zero])
  have hFh : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F := fun l c hc ↦
    mem_gr_of_map_mem (𝒳 := 𝓜.gr) hi ht.map_mem (by
      rw [← hF]; exact Φ'.isHomog_F l _ (map_mem_wt _ _ _ hc))
  have hE := expo_map_of_extends hFh hF1 hs.map_mem ht.map_mem hF
  refine ⟨⟨F, hF1, hFh, fun l a ha x c ↦ hi ?_, fun c ↦ hi ?_, fun a c ↦ hφ ?_⟩, hF⟩
  · rw [← hF, GSym.map_ι_mul, hs.map_smul, Φ'.isLin_F.map_smul_mul, zero_mul, Int.negOnePow_zero,
      one_smul, ht.map_smul, ← hF, GSym.map_ι_mul]
  · rw [ht.map_q, ← hE, Φ'.map_q, ← map_coder j hs.map_mem hs.map_q, hF]
  · rw [hs.map_Q, Φ'.map_Q, hE, ht.map_Q]

omit [IsScalarTower k A' W'] [IsScalarTower k A' M'] in
/-- The identity of `s'` is the extension of the identity of `s`. -/
theorem id_map_of_extends [IsScalarTower k A W] [IsScalarTower k A' W']
    (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l) (c : GSym 𝓦.gr) :
    (LInfHom.id s'.toPreLInfAlgebroid).F (GSym.map j hj c) =
      j ((LInfHom.id s.toPreLInfAlgebroid).F c) :=
  letter_map hj c

section Composition

variable {R : Type*} [AddCommGroup R] [Module k R] [Module A R] [IsScalarTower k A R]
  {R' : Type*} [AddCommGroup R'] [Module k R'] [Module A' R'] [IsScalarTower k A' R']
  {𝓡 : GrModule 𝓐 R} {𝓡' : GrModule 𝓐' R'} {r : LInfAlgebroid 𝓡} {r' : LInfAlgebroid 𝓡'}
  {e : R →ₗ[k] R'}

omit [IsScalarTower k A' W'] [IsScalarTower k A' M'] in
/-- If `Φ'` extends `Φ` and `Ψ'` extends `Ψ`, then `Ψ' ∘ Φ'` extends `Ψ ∘ Φ`. -/
theorem comp_map_of_extends {Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
    {Ψ : LInfHom t.toPreLInfAlgebroid r.toPreLInfAlgebroid}
    {Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid}
    {Ψ' : LInfHom t'.toPreLInfAlgebroid r'.toPreLInfAlgebroid}
    (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l) (hi : ∀ l, ∀ x ∈ 𝓜.gr l, i x ∈ 𝓜'.gr l)
    (hΦ : ∀ c, Φ'.F (GSym.map j hj c) = i (Φ.F c)) (hΨ : ∀ c, Ψ'.F (GSym.map i hi c) = e (Ψ.F c))
    (c : GSym 𝓦.gr) : (Ψ'.comp Φ').F (GSym.map j hj c) = e ((Ψ.comp Φ).F c) := by
  rw [LInfHom.comp_F, LInfHom.comp_F, expo_map_of_extends Φ.isHomog_F Φ.F_one hj hi hΦ, hΨ]

end Composition

end Morphisms

/-! ### Morphisms over a target with injective anchor -/

section Over

variable {k A A' : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module A' M'] [IsScalarTower k A' M']
  {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
  {L' : Type*} [AddCommGroup L'] [Module k L'] [Module A' L'] [IsScalarTower k A' L']
  {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {𝓜 : GrModule 𝓐 M} {𝓜' : GrModule 𝓐' M'}
  {𝓛 : GrModule 𝓐 L} {𝓛' : GrModule 𝓐' L'} {j : W →ₗ[k] W'} {i : M →ₗ[k] M'} {g : L →ₗ[k] L'}
  {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'} {t : LInfAlgebroid 𝓜} {t' : LInfAlgebroid 𝓜'}
  {ℓ : LInfAlgebroid 𝓛} {ℓ' : LInfAlgebroid 𝓛'}
  {p : W →ₗ[A] L} {q : M →ₗ[A] L} {p' : W' →ₗ[A'] L'} {q' : M' →ₗ[A'] L'}

/-- Let `p`, `q` and `p'`, `q'` be strict morphisms to `ℓ` and to `ℓ'`, and let `g` be a linear map
from `ℓ` to `ℓ'` with `p' ∘ j = g ∘ p` and `q' ∘ i = g ∘ q`. Let `Φ` be a morphism from `s` to `t`
over `ℓ`. Then the anchors of `s'` and `t'` correspond to each other on the words of `𝓦`. -/
theorem anchor_eq_of_over (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l)
    (hi : ∀ l, ∀ x ∈ 𝓜.gr l, i x ∈ 𝓜'.gr l) (hg : ∀ l, ∀ x ∈ 𝓛.gr l, g x ∈ 𝓛'.gr l)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    {Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
    (hΦ : ∀ c, q (Φ.F c) = p (letter 𝓦.gr c)) (a : A') (c : GSym 𝓦.gr) :
    s'.Q a (GSym.map j hj c) = t'.Q a (GSym.map i hi (expo (ℳ := 𝓜.gr) Φ.F c)) := by
  have h₁ (c : GSym 𝓦.gr) : GSym.map (p'.restrictScalars k) hp'.map_mem (GSym.map j hj c) =
      GSym.map g hg (GSym.map (p.restrictScalars k) hp.map_mem c) :=
    (GSym.map_map_of_eq hj hp'.map_mem (h := g ∘ₗ p.restrictScalars k)
      (fun l x hx ↦ hg l _ (hp.map_mem l x hx)) hgp c).trans (GSym.map_map hp.map_mem hg c).symm
  have h₂ (c : GSym 𝓜.gr) : GSym.map (q'.restrictScalars k) hq'.map_mem (GSym.map i hi c) =
      GSym.map g hg (GSym.map (q.restrictScalars k) hq.map_mem c) :=
    (GSym.map_map_of_eq hi hq'.map_mem (h := g ∘ₗ q.restrictScalars k)
      (fun l x hx ↦ hg l _ (hq.map_mem l x hx)) hgq c).trans (GSym.map_map hq.map_mem hg c).symm
  rw [hp'.map_Q, hq'.map_Q, h₁, h₂, map_expo Φ.isHomog_F Φ.F_one (q.restrictScalars k) hq.map_mem,
    ← expo_comp_letter (p.restrictScalars k) hp.map_mem]
  exact congrArg (fun f ↦ ℓ'.Q a (GSym.map g hg (expo (ℳ := 𝓛.gr) f c)))
    (LinearMap.ext fun c ↦ (hΦ c).symm)

/-- **Extension of scalars for `L∞`-morphisms over a target with injective anchor.** Let `𝓦'` be the
base change of `𝓦` along `φ`, let `j` and `i` be strict morphisms over `φ`, and let `g` be a linear
map of degree zero from `ℓ` to `ℓ'`. Let these maps commute with strict morphisms to `ℓ` and `ℓ'`.
In `ℓ` let every element with zero anchor be zero. Then every `L∞`-morphism from `s` to `t` extends
in exactly one way to an `L∞`-morphism from `s'` to `t'`. -/
theorem existsUnique_hom_over (hj : IsBaseChange φ 𝓦 𝓦' j)
    (hs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (ht : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : ∀ l, ∀ x ∈ 𝓛.gr l, g x ∈ 𝓛'.gr l)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓛.gr x) = 0) → x = 0)
    (Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    ∃! Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid,
      ∀ c, Φ'.F (GSym.map j hj.map_mem c) = i (Φ.F c) :=
  existsUnique_hom_of_isBaseChange hj hs ht Φ <| anchor_eq_of_over hj.map_mem ht.map_mem hg hp hq
    hp' hq' hgp hgq fun c ↦ (LInfHom.toLInfHom_comp_F hq Φ c).symm.trans <|
      congrArg (fun G ↦ LInfHom.F G c)
        (LInfHom.eq_of_injective_anchor hinj (hq.toLInfHom.comp Φ) hp.toLInfHom)

end Over

/-! ### Weights -/

section Weights

variable {k W W' N N' : Type*} [CommRing k] [AddCommGroup W] [Module k W] [AddCommGroup W']
  [Module k W'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] [Decomposition 𝒰] {𝒲' : ℤ → Submodule k W'}
  [Decomposition 𝒲'] {𝒩 : ℤ → Submodule k N} {j : W →ₗ[k] W'}

omit [Decomposition 𝒰] in
/-- If the components of given degree of an element of weight `d` have the weight `d`, then the same
holds for the images of the weights under a map of degree zero. -/
theorem Compatible.map (h : Compatible 𝒰 𝒲) (hj : ∀ l, ∀ x ∈ 𝒲 l, j x ∈ 𝒲' l) :
    Compatible (fun d ↦ (𝒰 d).map j) 𝒲' := by
  rintro d _ ⟨x, hx, rfl⟩ l
  exact ⟨decompose 𝒲 x l, h d x hx l, map_decompose_of_homog hj x l⟩

/-- The words of total weight `D` in the images of the letters with weights are the images of the
words of total weight `D`. -/
theorem wordWeight_map_le (h : Compatible 𝒲 𝒰) (hj : ∀ l, ∀ x ∈ 𝒲 l, j x ∈ 𝒲' l) (D : ℤ) :
    wordWeight 𝒲' (fun d ↦ (𝒰 d).map j) D ≤
      (wordWeight 𝒲 𝒰 D).map (GSym.map j hj).toLinearMap := Submodule.span_le.2 fun c hc ↦ by
  induction hc with
  | one => exact ⟨1, one_mem_wordWeight, map_one (GSym.map j hj)⟩
  | @cons l d D x c hx hx' _ ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    obtain ⟨y, hy, rfl⟩ := hx'
    refine ⟨ι 𝒲 (decompose 𝒲 y l) * b, ι_mul_mem_wordWeight_of_mem (decompose 𝒲 y l).2
      (h.symm d y hy l) hb, ?_⟩
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, GSym.map_ι_mul,
      map_decompose_of_homog hj, decompose_of_mem_same _ hx]

/-- If a map of words has the weight `e`, then so does every extension of it, for the images of the
weights. -/
theorem HasWeight.of_extends (h : Compatible 𝒲 𝒰) (hj : ∀ l, ∀ x ∈ 𝒲 l, j x ∈ 𝒲' l)
    {i : N →ₗ[k] N'} {f : GSym 𝒲 →ₗ[k] N} {f' : GSym 𝒲' →ₗ[k] N'}
    (hf' : ∀ c, f' (GSym.map j hj c) = i (f c)) {e : ℤ} (hf : HasWeight 𝒲 𝒰 𝒩 e f) :
    HasWeight 𝒲' (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒩 d).map i) e f' := fun D c hc ↦ by
  obtain ⟨b, hb, rfl⟩ := wordWeight_map_le h hj D hc
  rw [AlgHom.toLinearMap_apply, hf']
  exact ⟨f b, hf D b hb, rfl⟩

omit [Decomposition 𝒲] [Decomposition 𝒰] [Decomposition 𝒲'] in
/-- Let `f'` extend `f`, and let the map `i` of the targets be injective. If `f'` has the weight `e`
for the images of the weights, then `f` has the weight `e`. -/
theorem HasWeight.restrict (hj : ∀ l, ∀ x ∈ 𝒲 l, j x ∈ 𝒲' l) {i : N →ₗ[k] N'}
    (hi : Function.Injective i) {f : GSym 𝒲 →ₗ[k] N} {f' : GSym 𝒲' →ₗ[k] N'}
    (hf' : ∀ c, f' (GSym.map j hj c) = i (f c)) {e : ℤ}
    (hf : HasWeight 𝒲' (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒩 d).map i) e f') :
    HasWeight 𝒲 𝒰 𝒩 e f := fun D c hc ↦ by
  obtain ⟨y, hy, h⟩ := hf D _
    (map_mem_wordWeight hj (fun _ _ hx ↦ Submodule.mem_map_of_mem hx) hc)
  rw [hf'] at h
  exact hi h ▸ hy

omit [Decomposition 𝒲'] in
/-- If a map has a weight for the images of the weights, then its values on the words in the images
of the letters are images. -/
theorem HasWeight.apply_mem_range (h : Compatible 𝒲 𝒰) (hj : ∀ l, ∀ x ∈ 𝒲 l, j x ∈ 𝒲' l)
    {i : N →ₗ[k] N'} {f' : GSym 𝒲' →ₗ[k] N'} {e : ℤ}
    (hf : HasWeight 𝒲' (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒩 d).map i) e f') (c : GSym 𝒲) :
    f' (GSym.map j hj c) ∈ LinearMap.range i := by
  let _ := wordDecomposition h
  induction c using Decomposition.inductionOn (wordWeight 𝒲 𝒰) with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add c c' hc hc' => rw [map_add, map_add]; exact add_mem hc hc'
  | @homogeneous D c =>
    exact LinearMap.map_le_range (hf D _
      (map_mem_wordWeight hj (fun _ _ hx ↦ Submodule.mem_map_of_mem hx) c.2))

end Weights

end Resolution
