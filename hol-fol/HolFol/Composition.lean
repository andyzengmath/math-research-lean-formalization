module

public import HolFol.Morphism

/-!
# Composition of `L∞`-morphisms

The composition of the coalgebra maps of `F` and `G` is the coalgebra map of `G ∘ expo F`
(`HolFol.GSym.expo_expo`). So the composition of two `L∞`-morphisms has the Taylor coefficients
`G ∘ expo F`. It is associative, and its identities are the strict morphisms of the identity maps.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

namespace GSym

variable {k : Type*} [CommRing k] [Algebra ℚ k]
variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {M : Type*} [AddCommGroup M] [Module k M] {ℳ : ℤ → Submodule k M} [Decomposition ℳ]
variable {P : Type*} [AddCommGroup P] [Module k P] {𝒰 : ℤ → Submodule k P} [Decomposition 𝒰]
variable {F : GSym 𝒲 →ₗ[k] M} {G : GSym ℳ →ₗ[k] P}

omit [Decomposition ℳ] [Decomposition 𝒰] in
theorem isHomog_comp_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0)
    (hG : IsHomog (gr ℳ) 𝒰 0 G) : IsHomog (gr 𝒲) 𝒰 0 (G ∘ₗ expo (ℳ := ℳ) F) := by
  have h := hG.comp (isHomog_expo hF hF1)
  rwa [add_zero] at h

omit [Decomposition 𝒰] in
/-- **Composition of coalgebra maps.** The composition of the coalgebra maps of `F` and `G` is the
coalgebra map of `G ∘ expo F`. -/
theorem expo_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (hG : IsHomog (gr ℳ) 𝒰 0 G)
    (hG1 : G 1 = 0) (c : GSym 𝒲) :
    expo (ℳ := 𝒰) G (expo (ℳ := ℳ) F c) = expo (ℳ := 𝒰) (G ∘ₗ expo (ℳ := ℳ) F) c := by
  have hH := isHomog_comp_expo hF hF1 hG
  have hH1 : (G ∘ₗ expo (ℳ := ℳ) F) 1 = 0 := by rw [LinearMap.comp_apply, expo_one hF1, hG1]
  refine LinearMap.congr_fun (f := expo (ℳ := 𝒰) G ∘ₗ expo (ℳ := ℳ) F)
    (ins_curry_unique (G ∘ₗ expo (ℳ := ℳ) F) (mulι (𝒲 := 𝒰)) ?_ (fun i x _ c ↦ ?_)
      fun i x _ c ↦ expo_ι_mul hH hH1 x c) c
  · rw [LinearMap.comp_apply, expo_one hF1, expo_one hG1, expo_one hH1]
  -- both sides are values of one trilinear map on the iterated coproduct of `c`
  let N : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] GSym 𝒰 :=
    ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x).compr₂ (ι 𝒰 ∘ₗ G)
  let T : GSym 𝒲 →ₗ[k] GSym 𝒲 ⊗[k] GSym 𝒲 →ₗ[k] GSym 𝒰 :=
    LinearMap.mk₂ k (fun a t ↦ LinearMap.mul' k (GSym 𝒰)
        (TensorProduct.map (N a) (expo (ℳ := 𝒰) G ∘ₗ expo (ℳ := ℳ) F) t))
      (fun a a' t ↦ by rw [map_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add])
      (fun r a t ↦ by rw [map_smul, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul])
      (fun a t t' ↦ by rw [map_add, map_add]) (fun r a t ↦ by rw [map_smul, map_smul])
  have h₁ : expo (ℳ := 𝒰) G ∘ₗ
      TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) =
      TensorProduct.lift T ∘ₗ LinearMap.lTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a v ↦ by
      have e : TensorProduct.lift ((mulι (𝒲 := 𝒰)).compl₂ (expo G) ∘ₗ
          curry G (F (ι 𝒲 x * a))) ∘ₗ TensorProduct.map (expo F) (expo F) = T a :=
        TensorProduct.ext' fun b d ↦ rfl
      change expo (ℳ := 𝒰) G (ι ℳ (F (ι 𝒲 x * a)) * expo F v) = T a (comul v)
      rw [expo_ι_mul hG hG1, ← e, LinearMap.comp_apply, ← comul_expo hF hF1]
      rfl
  have h₂ : TensorProduct.lift ((mulι (𝒲 := 𝒰)).compl₂ (expo (ℳ := 𝒰) G ∘ₗ expo (ℳ := ℳ) F) ∘ₗ
      curry (G ∘ₗ expo (ℳ := ℳ) F) x) = TensorProduct.lift T ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a d ↦ by
      have e : LinearMap.mulRight k (expo (ℳ := 𝒰) G (expo (ℳ := ℳ) F d)) ∘ₗ ι 𝒰 ∘ₗ G ∘ₗ
          TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) =
          TensorProduct.lift T ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
            (TensorProduct.mk k _ _).flip d :=
        TensorProduct.ext' fun a b ↦ rfl
      change ι 𝒰 (G (expo (ℳ := ℳ) F (ι 𝒲 x * a))) * expo (ℳ := 𝒰) G (expo (ℳ := ℳ) F d) = _
      rw [expo_ι_mul hF hF1]
      exact LinearMap.congr_fun e (comul a)
  have h₁' := LinearMap.congr_fun h₁ (comul c)
  have h₂' := LinearMap.congr_fun h₂ (comul c)
  rw [LinearMap.comp_apply, expo_ι_mul hF hF1]
  refine h₁'.trans (Eq.trans ?_ h₂'.symm)
  exact congrArg (TensorProduct.lift T) (comul_coassoc c).symm

end GSym

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable {P : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {𝓟 : GrModule 𝓐 P} {𝓝 : GrModule 𝓐 N}

omit [IsScalarTower k A W] [IsScalarTower k A M] in
/-- The composition of a multilinear map with the coalgebra map of a multilinear map of degree zero
is multilinear. -/
theorem IsLin.comp_expo {m : ℤ} {f : GSym 𝓜.gr →ₗ[k] N} (hf : IsLin 𝓜 m f)
    {F : GSym 𝓦.gr →ₗ[k] M} (hF : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F) (hF1 : F 1 = 0)
    (hF' : IsLin 𝓦 0 F) : IsLin 𝓦 m (f ∘ₗ expo (ℳ := 𝓜.gr) F) := fun i a ha x c ↦ by
  have h : f ∘ₗ TensorProduct.lift ((mulι (𝒲 := 𝓜.gr)).compl₂ (expo F) ∘ₗ GSym.curry F (a • x)) =
      (m * i).negOnePow • a • f ∘ₗ TensorProduct.lift
        ((mulι (𝒲 := 𝓜.gr)).compl₂ (expo F) ∘ₗ GSym.curry F x) :=
    TensorProduct.ext' fun u v ↦ by
      change f (ι 𝓜.gr (F (ι 𝓦.gr (a • x) * u)) * expo F v) =
        (m * i).negOnePow • a • f (ι 𝓜.gr (F (ι 𝓦.gr x * u)) * expo F v)
      rw [hF' ha, zero_mul, Int.negOnePow_zero, one_smul, hf ha]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, expo_ι_mul hF hF1, expo_ι_mul hF hF1]
  exact LinearMap.congr_fun h (comul c)

omit [Algebra ℚ k] in
/-- The identity is a strict morphism. -/
theorem IsStrictHom.refl (s : PreLInfAlgebroid 𝓦) : IsStrictHom s s .id where
  map_mem _ _ hx := hx
  map_q c := congrArg s.q (GSym.map_id_apply _ (fun _ ↦ rfl) c).symm
  map_Q a c := congrArg (s.Q a) (GSym.map_id_apply _ (fun _ ↦ rfl) c).symm

namespace LInfHom

variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {r : PreLInfAlgebroid 𝓟}
  {u : PreLInfAlgebroid 𝓝}

omit [IsScalarTower k A W] [IsScalarTower k A M] in
/-- The coalgebra map of an `L∞`-morphism commutes with the coderivations. -/
theorem coder_expo (F : LInfHom s t) (c : GSym 𝓦.gr) :
    coder t.q (expo F.F c) = expo F.F (coder s.q c) := by
  rw [GSym.coder_expo F.isHomog_F F.F_one, expo_coder F.isHomog_F F.F_one s.isHomog_q s.q_one]
  exact congrArg (ins · _ c) (LinearMap.ext F.map_q)

/-- The composition of `L∞`-morphisms: first `F`, then `G`. -/
noncomputable def comp (G : LInfHom t r) (F : LInfHom s t) : LInfHom s r where
  F := G.F ∘ₗ expo F.F
  F_one := by rw [LinearMap.comp_apply, expo_one F.F_one, G.F_one]
  isHomog_F := isHomog_comp_expo F.isHomog_F F.F_one G.isHomog_F
  isLin_F := G.isLin_F.comp_expo F.isHomog_F F.F_one F.isLin_F
  map_q c := by
    rw [← expo_expo F.isHomog_F F.F_one G.isHomog_F G.F_one, G.map_q, F.coder_expo,
      LinearMap.comp_apply]
  map_Q a c := by
    rw [← expo_expo F.isHomog_F F.F_one G.isHomog_F G.F_one, ← G.map_Q, F.map_Q]

omit [IsScalarTower k A W] [IsScalarTower k A M] in
@[simp]
theorem comp_F (G : LInfHom t r) (F : LInfHom s t) (c : GSym 𝓦.gr) :
    (G.comp F).F c = G.F (expo F.F c) := rfl

omit [IsScalarTower k A W] [IsScalarTower k A M] in
/-- The coalgebra map of a composition is the composition of the coalgebra maps. -/
theorem expo_comp (G : LInfHom t r) (F : LInfHom s t) (c : GSym 𝓦.gr) :
    expo (ℳ := 𝓟.gr) (G.comp F).F c = expo G.F (expo F.F c) :=
  (expo_expo F.isHomog_F F.F_one G.isHomog_F G.F_one c).symm

omit [IsScalarTower k A W] [IsScalarTower k A M] in
theorem comp_assoc (H : LInfHom r u) (G : LInfHom t r) (F : LInfHom s t) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  ext (LinearMap.ext fun c ↦ by rw [comp_F, comp_F, comp_F, expo_comp])

variable (s) in
/-- The identity, a strict morphism. -/
protected noncomputable def id : LInfHom s s := (IsStrictHom.refl s).toLInfHom

theorem id_F (c : GSym 𝓦.gr) : (LInfHom.id s).F c = letter 𝓦.gr c := rfl

theorem expo_id (c : GSym 𝓦.gr) : expo (LInfHom.id s).F c = c :=
  (expo_comp_letter (LinearMap.id : W →ₗ[k] W) (fun _ _ hx ↦ hx) c).trans
    (GSym.map_id_apply _ (fun _ ↦ rfl) c)

@[simp]
theorem comp_id (F : LInfHom s t) : F.comp (.id s) = F :=
  ext (LinearMap.ext fun c ↦ congrArg F.F (expo_id c))

omit [IsScalarTower k A W] in
@[simp]
theorem id_comp (F : LInfHom s t) : (LInfHom.id t).comp F = F :=
  ext (LinearMap.ext fun c ↦ letter_expo F.isHomog_F F.F_one c)

end LInfHom

namespace IsStrictHom

variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {r : PreLInfAlgebroid 𝓟}
  {p : W →ₗ[A] M} {p' : M →ₗ[A] P}

omit [Algebra ℚ k] in
theorem comp (hp' : IsStrictHom t r p') (hp : IsStrictHom s t p) : IsStrictHom s r (p' ∘ₗ p) where
  map_mem i x hx := hp'.map_mem i _ (hp.map_mem i x hx)
  map_q c := by
    rw [LinearMap.comp_apply, hp.map_q, hp'.map_q, GSym.map_map]
    rfl
  map_Q a c := by
    rw [hp.map_Q, hp'.map_Q, GSym.map_map]
    rfl

/-- The composition of two strict morphisms, as `L∞`-morphisms, is the strict morphism given by the
composition of the linear maps. -/
theorem toLInfHom_comp (hp' : IsStrictHom t r p') (hp : IsStrictHom s t p) :
    (hp'.comp hp).toLInfHom = hp'.toLInfHom.comp hp.toLInfHom :=
  LInfHom.ext (LinearMap.ext fun c ↦ by
    change p' (p (letter _ c)) = p' (letter _ (expo (p.restrictScalars k ∘ₗ letter 𝓦.gr) c))
    rw [expo_comp_letter _ hp.map_mem, letter_map]
    rfl)

end IsStrictHom

namespace LInfHom

variable {s : PreLInfAlgebroid 𝓜} {t : PreLInfAlgebroid 𝓦} {r : PreLInfAlgebroid 𝓟} {j : W →ₗ[A] M}

omit [IsScalarTower k A P] in
theorem toLInfHom_comp_F (hj : IsStrictHom t s j) (G : LInfHom r t) (c : GSym 𝓟.gr) :
    (hj.toLInfHom.comp G).F c = j (G.F c) :=
  congrArg j (letter_expo G.isHomog_F G.F_one c)

omit [IsScalarTower k A P] in
/-- An `L∞`-morphism whose values lie in the image of an injective strict morphism factors through
this strict morphism in a unique way. -/
theorem existsUnique_comp_eq (hj : IsStrictHom t s j) (hj' : Function.Injective j)
    (F : LInfHom r s) (h : ∀ c, F.F c ∈ LinearMap.range j) :
    ∃! G : LInfHom r t, hj.toLInfHom.comp G = F := by
  let e := LinearEquiv.ofInjective (j.restrictScalars k) hj'
  let G : GSym 𝓟.gr →ₗ[k] W := e.symm.toLinearMap ∘ₗ F.F.codRestrict _ h
  have hG (c) : j (G c) = F.F c := congrArg Subtype.val (e.apply_symm_apply _)
  have hG1 : G 1 = 0 := hj' (by rw [hG, F.F_one, map_zero])
  have hGh : IsHomog (GSym.gr 𝓟.gr) 𝓦.gr 0 G := fun i c hc ↦
    mem_gr_of_map_mem (f := j) hj' hj.map_mem (by rw [hG]; exact F.isHomog_F i c hc)
  have hE (c) : GSym.map _ hj.map_mem (expo (ℳ := 𝓦.gr) G c) = expo (ℳ := 𝓜.gr) F.F c :=
    (map_expo hGh hG1 _ _ c).trans
      (congrArg (fun f ↦ expo (ℳ := 𝓜.gr) f c) (LinearMap.ext hG))
  refine ⟨⟨G, hG1, hGh, fun i a ha x c ↦ hj' ?_, fun c ↦ hj' ?_, fun a c ↦ ?_⟩,
    LInfHom.ext (LinearMap.ext fun c ↦ (toLInfHom_comp_F hj _ c).trans (hG c)), fun G' hG' ↦
      LInfHom.ext (LinearMap.ext fun c ↦ hj' ?_)⟩
  · rw [hG, F.isLin_F ha, zero_mul, Int.negOnePow_zero, one_smul, one_smul, map_smul, hG]
  · rw [hj.map_q, hE, F.map_q, hG]
  · rw [hj.map_Q, hE, F.map_Q]
  · rw [← toLInfHom_comp_F hj, hG', hG]

end LInfHom

end HolFol
