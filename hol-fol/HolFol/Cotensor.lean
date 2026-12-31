module

public import HolFol.InjectiveAnchor

/-!
# Extensions with constant image along the parameters

Let `p : s → ℓ` be a strict morphism of `L∞`-algebroids over `𝓐`, and let `𝓑` be a nonzero algebra
of parameters. The scalar extension `𝓑 ⊗ s` is an `L∞`-algebroid over `𝓑 ⊗ 𝓐`. The elements whose
image in `𝓑 ⊗ ℓ` is constant along the parameters, that is, of the form `1 ⊗ m`, form an
`L∞`-algebroid over `𝓐` itself, the pullback of `𝓑 ⊗ s → 𝓑 ⊗ ℓ ← ℓ`:

* `HolFol.cotensorSub`, `HolFol.DGModule.cotensor`, `HolFol.LInfAlgebroid.cotensor`: the module, the
  dg module and the `L∞`-algebroid;
* `HolFol.LInfAlgebroid.coe_cotensor_q`: its brackets are the restrictions of those of `𝓑 ⊗ s`;
* `HolFol.cotensorProj`, `HolFol.LInfAlgebroid.isStrictHom_cotensorProj`: the projection to `ℓ` is a
  strict morphism;
* `HolFol.cotensorMap`, `HolFol.LInfAlgebroid.isStrictHom_cotensorMap`: a homomorphism of algebras
  of parameters induces a strict morphism of these extensions;
* `HolFol.LInfHom.exists_cotensorEquiv`: suppose that an element of `ℓ` with zero anchor is zero,
  for example that `ℓ` is the algebroid of all derivations and `p` is the anchor. If there is an
  `L∞`-morphism from `r` to `ℓ`, then the `L∞`-morphisms from `𝓑 ⊗ r` to `𝓑 ⊗ s` are the
  `L∞`-morphisms over `𝓐` from `r` to this extension.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section Definition

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} (𝓑 : Cdga k B)
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable (𝓦 : DGModule 𝓐 W) (𝓜 : DGModule 𝓐 M)

/-- The elements `z` of `𝓑 ⊗ 𝓦` whose image `p z` in `𝓑 ⊗ 𝓜` is constant along the parameters, that
is, of the form `1 ⊗ m`. -/
noncomputable def cotensorSub (p : W →ₗ[A] M) : Submodule k (TMod 𝓑 𝓦.toGrModule) :=
  (LinearMap.range (tmk 𝓑 𝓜.toGrModule 1)).comap
    ((lmap 𝓑 (𝓜 := 𝓜.toGrModule) p).restrictScalars k)

variable {𝓑 𝓦 𝓜} {p : W →ₗ[A] M}

theorem mem_cotensorSub {z : TMod 𝓑 𝓦.toGrModule} : z ∈ cotensorSub 𝓑 𝓦 𝓜 p ↔
    ∃ m, lmap 𝓑 (𝓜 := 𝓜.toGrModule) p z = tmk 𝓑 𝓜.toGrModule 1 m :=
  exists_congr fun _ ↦ eq_comm

/-- An element `a` of `𝓐` acts as `1 ⊗ a`. -/
noncomputable instance : Module A (cotensorSub 𝓑 𝓦 𝓜 p) where
  smul a z := ⟨tm 𝓑 𝓐 1 a • z.1, mem_cotensorSub.2 <|
    let ⟨m, hm⟩ := mem_cotensorSub.1 z.2
    ⟨a • m, by rw [map_smul, hm, ParamExt.one_tm_smul_one_tmk]⟩⟩
  one_smul z := Subtype.ext (one_smul (TAlg 𝓑 𝓐) z.1)
  mul_smul a b z := Subtype.ext <|
    (congrArg (· • z.1) (ParamExt.one_tm_mul_one_tm a b).symm).trans (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a b z := Subtype.ext <|
    (congrArg (· • z.1) (map_add (tm 𝓑 𝓐 1) a b)).trans (add_smul _ _ _)
  zero_smul z := Subtype.ext <|
    (congrArg (· • z.1) (map_zero (tm 𝓑 𝓐 1))).trans (zero_smul _ _)

theorem coe_smul_cotensorSub (a : A) (z : cotensorSub 𝓑 𝓦 𝓜 p) :
    ((a • z : cotensorSub 𝓑 𝓦 𝓜 p) : TMod 𝓑 𝓦.toGrModule) = tm 𝓑 𝓐 1 a • z.1 := rfl

instance : IsScalarTower k A (cotensorSub 𝓑 𝓦 𝓜 p) :=
  ⟨fun r a z ↦ Subtype.ext <| by
    rw [coe_smul_cotensorSub, map_smul, smul_assoc]
    rfl⟩

variable [Nontrivial B]

omit [IsScalarTower k A M] in
theorem tmk_one_injective (𝓜 : GrModule 𝓐 M) : Function.Injective (tmk 𝓑 𝓜 1) :=
  Module.Flat.tensorProduct_mk_injective k M B

theorem tm_one_injective : Function.Injective (tm 𝓑 𝓐 1) :=
  (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).injective.comp (Module.Flat.tensorProduct_mk_injective k A B)

variable (𝓑 𝓦 𝓜 p) in
/-- The projection to `𝓜`. It takes `z` to the element `m` with `p z = 1 ⊗ m`. -/
noncomputable def cotensorProj : cotensorSub 𝓑 𝓦 𝓜 p →ₗ[A] M where
  toFun z := (mem_cotensorSub.1 z.2).choose
  map_add' z z' := tmk_one_injective (𝓑 := 𝓑) 𝓜.toGrModule <| by
    rw [map_add, ← (mem_cotensorSub.1 z.2).choose_spec, ← (mem_cotensorSub.1 z'.2).choose_spec,
      ← (mem_cotensorSub.1 (z + z').2).choose_spec]
    exact map_add _ _ _
  map_smul' a z := tmk_one_injective (𝓑 := 𝓑) 𝓜.toGrModule <| by
    rw [RingHom.id_apply, ← ParamExt.one_tm_smul_one_tmk, ← (mem_cotensorSub.1 z.2).choose_spec,
      ← (mem_cotensorSub.1 (a • z).2).choose_spec]
    exact map_smul _ _ _

theorem lmap_cotensor (z : cotensorSub 𝓑 𝓦 𝓜 p) :
    lmap 𝓑 (𝓜 := 𝓜.toGrModule) p z.1 = tmk 𝓑 𝓜.toGrModule 1 (cotensorProj 𝓑 𝓦 𝓜 p z) :=
  (mem_cotensorSub.1 z.2).choose_spec

variable (𝓑) in
/-- The dg module over `𝓐` of the elements of `𝓑 ⊗ 𝓦` with constant image in `𝓑 ⊗ 𝓜`. -/
noncomputable def DGModule.cotensor (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) : DGModule 𝓐 (cotensorSub 𝓑 𝓦 𝓜 p) where
  gr i := ((𝓦.tensor 𝓑).gr i).comap (cotensorSub 𝓑 𝓦 𝓜 p).subtype
  decomposition := decompositionComap _ Subtype.val_injective fun i z ↦ by
    refine ⟨⟨decompose (𝓦.tensor 𝓑).gr z.1 i, mem_cotensorSub.2
      ⟨decompose 𝓜.gr (cotensorProj 𝓑 𝓦 𝓜 p z) i, ?_⟩⟩, rfl⟩
    rw [map_decompose_of_homog (𝒴 := (𝓜.tensor 𝓑).gr) (lmap_mem p hp), lmap_cotensor,
      map_decompose_of_homog (𝒴 := (𝓜.tensor 𝓑).gr) (f := tmk 𝓑 𝓜.toGrModule 1)
        fun _ _ h ↦ tmk_one_mem h]
  smul_mem ha hx := (𝓦.tensor 𝓑).smul_mem (ParamExt.one_tm_mem ha) hx
  d := ((𝓦.tensor 𝓑).d ∘ₗ (cotensorSub 𝓑 𝓦 𝓜 p).subtype).codRestrict _ fun z ↦
    mem_cotensorSub.2 ⟨𝓜.d (cotensorProj 𝓑 𝓦 𝓜 p z), by
      rw [← tensor_d_tmk_one, ← lmap_cotensor]
      exact lmap_d p hd _⟩
  d_mem hx := (𝓦.tensor 𝓑).d_mem hx
  d_smul {i a} ha z := Subtype.ext <| by
    refine ((𝓦.tensor 𝓑).d_smul (ParamExt.one_tm_mem ha) z.1).trans ?_
    exact congrArg (· • z.1 + i.negOnePow • tm 𝓑 𝓐 1 a • (𝓦.tensor 𝓑).d z.1)
      ((inclA 𝓑 𝓐).map_d a).symm
  d_d z := Subtype.ext ((𝓦.tensor 𝓑).d_d z.1)

variable {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
  (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)

omit [Nontrivial B] in
include hs hℓ hp in
/-- A strict morphism commutes with the differentials. -/
theorem IsStrictHom.apply_d (x : W) : p (𝓦.d x) = 𝓜.d (p x) := by
  rw [← hs, hp.map_q, map_ι, hℓ]
  rfl

/-- The projection has degree zero. -/
theorem cotensorProj_mem (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) (i : ℤ) (z : cotensorSub 𝓑 𝓦 𝓜 p)
    (hz : z ∈ (DGModule.cotensor 𝓑 hp hd).gr i) :
    (cotensorProj 𝓑 𝓦 𝓜 p).restrictScalars k z ∈ 𝓜.gr i :=
  mem_gr_of_map_mem (𝒳 := 𝓜.gr) (tmk_one_injective (𝓑 := 𝓑) 𝓜.toGrModule)
    (fun _ _ h ↦ tmk_one_mem h) (by
      have := lmap_mem (𝓑 := 𝓑) p hp i z.1 hz
      rwa [lmap_cotensor] at this)

/-- The words of `𝓑 ⊗ 𝓦` in letters with constant image have constant image. -/
theorem map_lmap_cotensor (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) (c : GSym (DGModule.cotensor 𝓑 hp hd).gr)
    (hj : ∀ i, ∀ z ∈ (DGModule.cotensor 𝓑 hp hd).gr i,
      (cotensorSub 𝓑 𝓦 𝓜 p).subtype z ∈ (𝓦.tensor 𝓑).gr i)
    (hl : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i,
      (lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k x ∈
        (𝓜.tensor 𝓑).gr i) :
    GSym.map ((lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k) hl
        (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype hj c) =
      incS 𝓑 𝓜.toGrModule (GSym.map ((cotensorProj 𝓑 𝓦 𝓜 p).restrictScalars k)
        (cotensorProj_mem hp hd) c) := by
  have e : (lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k ∘ₗ
      (cotensorSub 𝓑 𝓦 𝓜 p).subtype =
        tmk 𝓑 𝓜.toGrModule 1 ∘ₗ (cotensorProj 𝓑 𝓦 𝓜 p).restrictScalars k :=
    LinearMap.ext lmap_cotensor
  refine (GSym.map_map _ _ c).trans (Eq.trans ?_ (GSym.map_map _ _ c).symm)
  congr 2

namespace LInfAlgebroid

variable (𝓑) in
include hp in
theorem exists_cotensor : ∃ t : LInfAlgebroid
    (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).toGrModule,
      (∀ c, (t.q c : TMod 𝓑 𝓦.toGrModule) = (s.tensor 𝓑 hs).q
        (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c)) ∧
      (∀ a c, tm 𝓑 𝓐 1 (t.Q a c) = (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 1 a)
        (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c)) ∧
      IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (cotensorProj 𝓑 𝓦 𝓜 p) := by
  have hpB := hp.tensor 𝓑 hs hℓ
  obtain ⟨-, hℓq, hℓQ, -⟩ := ℓ.tensor_spec 𝓑 hℓ
  have key := map_lmap_cotensor (𝓑 := 𝓑) hp.map_mem (hp.apply_d hs hℓ)
  have hq (c) : lmap 𝓑 (𝓜 := 𝓜.toGrModule) p ((s.tensor 𝓑 hs).q
      (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c)) = tmk 𝓑 𝓜.toGrModule 1
        (ℓ.q (GSym.map _ (cotensorProj_mem hp.map_mem (hp.apply_d hs hℓ)) c)) := by
    rw [← hℓq, ← key c (fun _ _ h ↦ h) hpB.map_mem]
    exact hpB.map_q _
  have hQ (a c) : tm 𝓑 𝓐 1 (ℓ.Q a (GSym.map _ (cotensorProj_mem hp.map_mem (hp.apply_d hs hℓ)) c)) =
      (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 1 a)
        (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c) := by
    rw [← hℓQ, ← key c (fun _ _ h ↦ h) hpB.map_mem]
    exact (hpB.map_Q _ _).symm
  obtain ⟨t, htq, htQ⟩ := LInfAlgebroid.exists_restrict (inclA 𝓑 𝓐) tm_one_injective
    (𝓦 := (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).toGrModule)
    (j := (cotensorSub 𝓑 𝓦 𝓜 p).subtype) Subtype.val_injective (fun _ _ h ↦ h) (fun _ _ ↦ rfl)
    (s.tensor 𝓑 hs)
    (q := ((s.tensor 𝓑 hs).q ∘ₗ (GSym.map _ (fun _ _ h ↦ h)).toLinearMap).codRestrict _
      fun c ↦ mem_cotensorSub.2 ⟨_, hq c⟩)
    (Q := ℓ.Q.compl₂ (GSym.map _
      (cotensorProj_mem hp.map_mem (hp.apply_d hs hℓ))).toLinearMap) (fun _ ↦ rfl) hQ
  refine ⟨t, fun c ↦ by rw [htq]; rfl, fun a c ↦ by rw [htQ]; exact hQ a c,
    cotensorProj_mem hp.map_mem (hp.apply_d hs hℓ),
    fun c ↦ tmk_one_injective (𝓑 := 𝓑) 𝓜.toGrModule ?_, fun a c ↦ by rw [htQ]; rfl⟩
  rw [← lmap_cotensor, htq]
  exact hq c

variable (𝓑) in
/-- **The extension with constant image.** Let `p` be a strict morphism from `s` to `ℓ`. The
elements of `𝓑 ⊗ 𝓦` whose image in `𝓑 ⊗ 𝓜` is constant along the parameters form an `L∞`-algebroid
over `𝓐`, the pullback of `𝓑 ⊗ s → 𝓑 ⊗ ℓ ← ℓ`. Its brackets are the restrictions of those of
`𝓑 ⊗ s`. -/
noncomputable def cotensor : LInfAlgebroid
    (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).toGrModule :=
  (exists_cotensor 𝓑 hs hℓ hp).choose

theorem coe_cotensor_q (c : GSym (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).gr) :
    ((cotensor 𝓑 hs hℓ hp).q c : TMod 𝓑 𝓦.toGrModule) = (s.tensor 𝓑 hs).q
      (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c) :=
  (exists_cotensor 𝓑 hs hℓ hp).choose_spec.1 c

theorem tm_cotensor_Q (a : A)
    (c : GSym (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).gr) :
    tm 𝓑 𝓐 1 ((cotensor 𝓑 hs hℓ hp).Q a c) = (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 1 a)
      (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c) :=
  (exists_cotensor 𝓑 hs hℓ hp).choose_spec.2.1 a c

/-- The projection to `ℓ` is a strict morphism. In particular the anchors of the extension are those
of `ℓ` on the images. -/
theorem isStrictHom_cotensorProj : IsStrictHom (cotensor 𝓑 hs hℓ hp).toPreLInfAlgebroid
    ℓ.toPreLInfAlgebroid (cotensorProj 𝓑 𝓦 𝓜 p) :=
  (exists_cotensor 𝓑 hs hℓ hp).choose_spec.2.2

/-- The anchor of an element of the extension is the anchor of its projection to `ℓ`. -/
theorem cotensor_Q_ι (a : A) (z : cotensorSub 𝓑 𝓦 𝓜 p) : (cotensor 𝓑 hs hℓ hp).Q a (ι _ z) =
    ℓ.Q a (ι 𝓜.gr (cotensorProj 𝓑 𝓦 𝓜 p z)) :=
  ((isStrictHom_cotensorProj hs hℓ hp).map_Q a _).trans (congrArg (ℓ.Q a) (map_ι _ _ z))

theorem cotensor_q_ι (z : cotensorSub 𝓑 𝓦 𝓜 p) : (cotensor 𝓑 hs hℓ hp).q (ι _ z) =
    (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).d z :=
  Subtype.ext <| (coe_cotensor_q hs hℓ hp _).trans <|
    (congrArg (s.tensor 𝓑 hs).q (map_ι _ _ z)).trans ((s.tensor_spec 𝓑 hs).1 z.1)

end LInfAlgebroid

section Parameters

variable {B' : Type*} [Ring B'] [Algebra k B'] {𝓑' : Cdga k B'}

variable (𝓦 𝓜 p) in
/-- The change of parameters `z ↦ (φ ⊗ 1) z` on the elements with constant image. -/
noncomputable def cotensorMap (φ : CdgaHom 𝓑 𝓑') :
    cotensorSub 𝓑 𝓦 𝓜 p →ₗ[A] cotensorSub 𝓑' 𝓦 𝓜 p where
  toFun z := ⟨bmap 𝓦.toGrModule φ z.1, mem_cotensorSub.2 <|
    let ⟨m, hm⟩ := mem_cotensorSub.1 z.2
    ⟨m, by rw [lmap_bmap, hm, bmap_tmk, map_one φ.toAlgHom]⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a z := Subtype.ext <| (bmap_smul φ (tm 𝓑 𝓐 1 a) z.1).trans <|
    congrArg (· • bmap 𝓦.toGrModule φ z.1)
      ((CdgaHom.tensor_tm φ 1 a).trans (by rw [map_one φ.toAlgHom]; rfl))

omit [Nontrivial B] in
theorem coe_cotensorMap (φ : CdgaHom 𝓑 𝓑') (z : cotensorSub 𝓑 𝓦 𝓜 p) :
    (cotensorMap 𝓦 𝓜 p φ z : TMod 𝓑' 𝓦.toGrModule) = bmap 𝓦.toGrModule φ z.1 := rfl

variable [Nontrivial B']

/-- The change of parameters is a strict morphism between the extensions with constant image. -/
theorem LInfAlgebroid.isStrictHom_cotensorMap (φ : CdgaHom 𝓑 𝓑') :
    IsStrictHom (cotensor 𝓑 hs hℓ hp).toPreLInfAlgebroid (cotensor 𝓑' hs hℓ hp).toPreLInfAlgebroid
      (cotensorMap 𝓦 𝓜 p φ) := by
  have hm (i : ℤ) (z : cotensorSub 𝓑 𝓦 𝓜 p)
      (hz : z ∈ (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).gr i) :
      (cotensorMap 𝓦 𝓜 p φ).restrictScalars k z ∈
        (DGModule.cotensor 𝓑' hp.map_mem (hp.apply_d hs hℓ)).gr i := bmap_mem φ i z.1 hz
  -- the words of `𝓑 ⊗ 𝓦` in letters with constant image
  have key (c : GSym (DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)).gr) :
      bmapS 𝓦.toGrModule φ (GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) c) =
        GSym.map (cotensorSub 𝓑' 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) (GSym.map _ hm c) := by
    refine (GSym.map_map _ _ c).trans (Eq.trans ?_ (GSym.map_map _ _ c).symm)
    congr 2
  have h1 (a : A) : (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 1 a) = tm 𝓑' 𝓐 1 a :=
    (CdgaHom.tensor_tm φ 1 a).trans (by rw [map_one φ.toAlgHom])
  refine ⟨hm, fun c ↦ Subtype.ext ?_, fun a c ↦ tm_one_injective (𝓐 := 𝓐) (𝓑 := 𝓑') ?_⟩
  · rw [coe_cotensorMap, coe_cotensor_q, coe_cotensor_q, ← key]
    exact ((s.tensor_bmap φ hs).1 _).symm
  · rw [tm_cotensor_Q, ← key, ← h1, ← h1, tm_cotensor_Q]
    exact ((s.tensor_bmap φ hs).2 _ _).symm

end Parameters

section Morphisms

variable [Algebra ℚ k]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {𝓥 : DGModule 𝓐 V} {r : LInfAlgebroid 𝓥.toGrModule} {hr : ∀ x, r.q (ι 𝓥.gr x) = 𝓥.d x}

/-- An `L∞`-morphism between the scalar extensions whose values on the words of `𝓥` have constant
image in `𝓑 ⊗ 𝓜` restricts to an `L∞`-morphism from `r` to the extension with constant image. -/
theorem LInfHom.exists_cotensor_of_mem
    (F : LInfHom (r.tensor 𝓑 hr).toPreLInfAlgebroid (s.tensor 𝓑 hs).toPreLInfAlgebroid)
    (hF : ∀ c, F.F (incS 𝓑 𝓥.toGrModule c) ∈ cotensorSub 𝓑 𝓦 𝓜 p) :
    ∃ G : LInfHom r.toPreLInfAlgebroid (LInfAlgebroid.cotensor 𝓑 hs hℓ hp).toPreLInfAlgebroid,
      ∀ c, (G.F c : TMod 𝓑 𝓦.toGrModule) = F.F (incS 𝓑 𝓥.toGrModule c) := by
  obtain ⟨-, hrq, hrQ, -⟩ := r.tensor_spec 𝓑 hr
  let C := DGModule.cotensor 𝓑 hp.map_mem (hp.apply_d hs hℓ)
  let G : GSym 𝓥.gr →ₗ[k] cotensorSub 𝓑 𝓦 𝓜 p :=
    (F.F ∘ₗ (incS 𝓑 𝓥.toGrModule).toLinearMap).codRestrict _ hF
  have hG (c) : (G c : TMod 𝓑 𝓦.toGrModule) = F.F (incS 𝓑 𝓥.toGrModule c) := rfl
  have hG1 : G 1 = 0 := Subtype.ext (by rw [hG, map_one, F.F_one]; rfl)
  have hGh : IsHomog (GSym.gr 𝓥.gr) C.gr 0 G := fun i c hc ↦
    F.isHomog_F i _ (map_mem_wt _ _ _ hc)
  have hE (c) : GSym.map (cotensorSub 𝓑 𝓦 𝓜 p).subtype (fun _ _ h ↦ h) (expo (ℳ := C.gr) G c) =
      expo (ℳ := (𝓦.tensor 𝓑).gr) F.F (incS 𝓑 𝓥.toGrModule c) :=
    (map_expo hGh hG1 _ _ c).trans (expo_map _ F.F c).symm
  refine ⟨⟨G, hG1, hGh, fun i a ha x c ↦ Subtype.ext ?_, fun c ↦ Subtype.ext ?_,
    fun a c ↦ tm_one_injective (𝓐 := 𝓐) (𝓑 := 𝓑) ?_⟩, hG⟩
  · rw [hG, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk,
      F.isLin_F (ParamExt.one_tm_mem ha), ← ParamExt.incS_ι_mul]
    rfl
  · rw [LInfAlgebroid.coe_cotensor_q, hE, F.map_q, hG]
    exact congrArg F.F (map_coder _ _ (fun c ↦ (hrq c).symm) c).symm
  · rw [LInfAlgebroid.tm_cotensor_Q, hE, ← F.map_Q, hrQ]

/-- Every `L∞`-morphism to the extension with constant image extends to the scalar extensions. -/
theorem LInfHom.exists_of_cotensor
    (G : LInfHom r.toPreLInfAlgebroid (LInfAlgebroid.cotensor 𝓑 hs hℓ hp).toPreLInfAlgebroid) :
    ∃ F : LInfHom (r.tensor 𝓑 hr).toPreLInfAlgebroid (s.tensor 𝓑 hs).toPreLInfAlgebroid,
      ∀ c, F.F (incS 𝓑 𝓥.toGrModule c) = G.F c := by
  have hE (c) := map_expo G.isHomog_F G.F_one (cotensorSub 𝓑 𝓦 𝓜 p).subtype
    (𝒰 := (𝓦.tensor 𝓑).gr) (fun _ _ h ↦ h) c
  refine LInfHom.exists_of_incS (f := (cotensorSub 𝓑 𝓦 𝓜 p).subtype ∘ₗ G.F) ?_
    (fun i c hc ↦ G.isHomog_F i c hc) (fun i a ha x c ↦ ?_) (fun c ↦ ?_) fun a c ↦ ?_
  · rw [LinearMap.comp_apply, G.F_one, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, G.isLin_F ha, zero_mul, Int.negOnePow_zero,
      one_smul]
    rfl
  · rw [← hE, ← LInfAlgebroid.coe_cotensor_q hs hℓ hp, G.map_q]
    rfl
  · rw [← hE, ← LInfAlgebroid.tm_cotensor_Q hs hℓ hp, G.map_Q]

/-- **Morphisms to the extension with constant image.** Suppose that an element of `ℓ` with zero
anchor is zero. Let `p` be a strict morphism from `s` to `ℓ`, and let `P` be an `L∞`-morphism from
`r` to `ℓ`. Then the `L∞`-morphisms from `𝓑 ⊗ r` to `𝓑 ⊗ s` are the `L∞`-morphisms over `𝓐` from `r`
to the extension of `s` with constant image. The bijection is the restriction to the words of
`𝓥`. -/
theorem LInfHom.exists_cotensorEquiv (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓜.gr x) = 0) → x = 0)
    (P : LInfHom r.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) :
    ∃ e : LInfHom (r.tensor 𝓑 hr).toPreLInfAlgebroid (s.tensor 𝓑 hs).toPreLInfAlgebroid ≃
        LInfHom r.toPreLInfAlgebroid (LInfAlgebroid.cotensor 𝓑 hs hℓ hp).toPreLInfAlgebroid,
      ∀ F c, ((e F).F c : TMod 𝓑 𝓦.toGrModule) = F.F (incS 𝓑 𝓥.toGrModule c) := by
  -- the composition with `p` is the scalar extension of `P`
  obtain ⟨P', hP'⟩ := P.exists_tensor (𝓑 := 𝓑) (hs := hr) (hs' := hℓ)
  have key (F : LInfHom (r.tensor 𝓑 hr).toPreLInfAlgebroid (s.tensor 𝓑 hs).toPreLInfAlgebroid) :
      (hp.tensor 𝓑 hs hℓ).toLInfHom.comp F = P' := LInfHom.eq_of_injective_anchor
    (fun _ hy ↦ ℓ.eq_zero_of_tensor_Q_eq_zero hℓ hinj fun a ↦ hy (tm 𝓑 𝓐 1 a)) _ _
  choose e he using fun F : LInfHom (r.tensor 𝓑 hr).toPreLInfAlgebroid
      (s.tensor 𝓑 hs).toPreLInfAlgebroid ↦ F.exists_cotensor_of_mem hs hℓ hp fun c ↦
    mem_cotensorSub.2 ⟨P.F c, (LInfHom.toLInfHom_comp_F _ F _).symm.trans <|
      (congrArg (fun G ↦ LInfHom.F G _) (key F)).trans (hP' c)⟩
  choose e' he' using LInfHom.exists_of_cotensor (𝓑 := 𝓑) (hr := hr) hs hℓ hp
  exact ⟨⟨e, e', fun F ↦ LInfHom.ext_incS fun c ↦ (he' _ c).trans (he F c),
    fun G ↦ LInfHom.ext (LinearMap.ext fun c ↦ Subtype.ext ((he _ c).trans (he' G c)))⟩, he⟩

end Morphisms

end Definition

end HolFol
