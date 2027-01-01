module

public import HolFol.Contractible

/-!
# The vertices of the spaces of structures and of comparisons

The algebra of polynomial forms on a point is the ground ring. Therefore the vertices of the
simplicial set `HolFol.structSSet` are the `L∞`-algebroids on `𝓦` itself, with the given
differential, for which `p` is a strict morphism to `ℓ`, and the vertices of `HolFol.homSSet` are
the `L∞`-morphisms from `s` to `s'` over `𝓜`. In both cases the bijection is the scalar extension to
the forms on the point. A contractible Kan complex is not empty, so the theorems on contractibility
contain the existence of a structure on `𝓦` and the existence of a comparison between two
structures.

We prove both statements for every algebra of parameters `𝓑` for which the map `k → 𝓑` is bijective.
For the structures `k` is any commutative ring, and for the comparisons it contains the rational
numbers.

* `HolFol.bijective_algebraMap_form_zero`: the polynomial forms on a point are the constants;
* `HolFol.bijective_tmk_one`, `HolFol.tensor_d_tmk_one`, `HolFol.bijective_incS`: for such
  parameters the scalar extension of a dg module is the module itself, and the same holds for its
  words;
* `HolFol.StructOver.exists_equiv`, `HolFol.structSSet_vertices`: the structures;
* `HolFol.LInfHom.exists_equiv`: for such parameters the `L∞`-morphisms between the scalar
  extensions are the `L∞`-morphisms from `s` to `s'`;
* `HolFol.HomOver.exists_equiv`, `HolFol.homSSet_vertices`: the comparisons.
-/

@[expose] public section

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite

section Words

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
variable {𝒳 : ℤ → Submodule k X} {𝒴 : ℤ → Submodule k Y}

/-- The maps of words of two maps of degree zero with composition the identity. -/
private theorem GSym.map_map_eq_self [Decomposition 𝒳] {f : X →ₗ[k] Y}
    (hf : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i) {g : Y →ₗ[k] X} (hg : ∀ i, ∀ y ∈ 𝒴 i, g y ∈ 𝒳 i)
    (h : ∀ x, g (f x) = x) (c : GSym 𝒳) : GSym.map g hg (GSym.map f hf c) = c := by
  refine LinearMap.congr_fun (f := (GSym.map g hg).toLinearMap ∘ₗ (GSym.map f hf).toLinearMap)
    (g := .id) (hom_ext (by simp) fun i x _ c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hc ⊢
  rw [map_mul, map_mul, map_ι, map_ι, hc, h]

/-- A bijective linear map of degree zero induces a bijective map of words. -/
theorem GSym.bijective_map [Decomposition 𝒳] [Decomposition 𝒴] {f : X →ₗ[k] Y}
    (hf : Function.Bijective f) (hf' : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i) :
    Function.Bijective (GSym.map f hf') := by
  let e := LinearEquiv.ofBijective f hf
  have h₁ (x) : e.symm (f x) = x := e.symm_apply_apply x
  have h₂ (y) : f (e.symm y) = y := e.apply_symm_apply y
  have hg : ∀ i, ∀ y ∈ 𝒴 i, e.symm.toLinearMap y ∈ 𝒳 i := fun i y hy ↦
    mem_gr_of_map_mem hf.1 hf' (by rwa [LinearEquiv.coe_toLinearMap, h₂])
  exact ⟨Function.LeftInverse.injective (map_map_eq_self hf' hg h₁),
    Function.RightInverse.surjective (map_map_eq_self hg hf' h₂)⟩

variable (𝒳) in
/-- The only words in the zero module are the constants. -/
theorem GSym.bijective_algebraMap [Subsingleton X] [Decomposition 𝒳] :
    Function.Bijective (algebraMap k (GSym 𝒳)) := by
  refine ⟨Function.LeftInverse.injective (g := counit 𝒳) fun r ↦ ?_, fun c ↦ ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, counit_one, smul_eq_mul, mul_one]
  · induction c using GSym.induction with
    | one => exact ⟨1, map_one _⟩
    | add c c' h h' =>
      obtain ⟨r, rfl⟩ := h
      obtain ⟨r', rfl⟩ := h'
      exact ⟨r + r', map_add _ _ _⟩
    | smul r c h =>
      obtain ⟨r', rfl⟩ := h
      exact ⟨r * r', by rw [map_mul, Algebra.smul_def]⟩
    | mul i x _ c _ => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero, zero_mul]⟩

end Words

/-- The polynomial forms on a point are the constants: the map `k → Ω (Δ ^ 0)` is bijective. -/
theorem bijective_algebraMap_form_zero (k : Type*) [CommRing k] :
    Function.Bijective (algebraMap k (Form k 0)) :=
  GSym.bijective_algebraMap (formGr k 0)

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

section Constants

/-- If `k → B` is bijective, then `x ↦ 1 ⊗ x` is a bijection from a module to its scalar
extension. -/
private theorem bijective_mk_one (hB : Function.Bijective (algebraMap k B)) (X : Type*)
    [AddCommGroup X] [Module k X] : Function.Bijective (TensorProduct.mk k B X 1) := by
  let e : k ≃ₗ[k] B := LinearEquiv.ofBijective (Algebra.linearMap k B) hB
  have he : e 1 = 1 := map_one (algebraMap k B)
  have h : ⇑(TensorProduct.mk k B X 1) =
      ⇑((TensorProduct.lid k X).symm ≪≫ₗ LinearEquiv.rTensor X e) := funext fun x ↦ by simp [he]
  rw [h]
  exact LinearEquiv.bijective _

variable (𝓐) in
/-- If `k → 𝓑` is bijective, then `a ↦ 1 ⊗ a` is a bijection `𝓐 → 𝓑 ⊗ 𝓐`. -/
theorem bijective_tm_one (hB : Function.Bijective (algebraMap k B)) :
    Function.Bijective (tm 𝓑 𝓐 1) :=
  (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).bijective.comp (bijective_mk_one hB A)

omit [IsScalarTower k A W] in
/-- If `k → 𝓑` is bijective, then `x ↦ 1 ⊗ x` is a bijection `𝓦 → 𝓑 ⊗ 𝓦`. -/
theorem bijective_tmk_one (hB : Function.Bijective (algebraMap k B)) (𝓦 : GrModule 𝓐 W) :
    Function.Bijective (tmk 𝓑 𝓦 1) :=
  bijective_mk_one hB W

/-- If `k → 𝓑` is bijective, then the words of `𝓦` are the words of `𝓑 ⊗ 𝓦`. -/
theorem bijective_incS (hB : Function.Bijective (algebraMap k B)) (𝓦 : GrModule 𝓐 W) :
    Function.Bijective (incS 𝓑 𝓦) :=
  GSym.bijective_map (bijective_tmk_one hB 𝓦) _

/-- The map `x ↦ 1 ⊗ x` commutes with the differentials. -/
theorem tensor_d_tmk_one (𝓑 : Cdga k B) (𝓦 : DGModule 𝓐 W) (x : W) :
    (𝓦.tensor 𝓑).d (tmk 𝓑 𝓦.toGrModule 1 x) = tmk 𝓑 𝓦.toGrModule 1 (𝓦.d x) := by
  have h := 𝓑.d_mul (SetLike.GradedOne.one_mem (A := 𝓑.gr)) 1
  rw [Int.negOnePow_zero, one_smul, mul_one, mul_one, one_mul] at h
  rw [tensor_d_tmk 𝓦 SetLike.GradedOne.one_mem, left_eq_add.1 h, map_zero, LinearMap.zero_apply,
    zero_add, Int.negOnePow_zero, one_smul]

/-- An element `a` has the same degree as `1 ⊗ a`. -/
private theorem mem_gr_of_tm_one (hB : Function.Bijective (algebraMap k B)) {i : ℤ} {a : A}
    (ha : tm 𝓑 𝓐 1 a ∈ (𝓑.tensor 𝓐).gr i) : a ∈ 𝓐.gr i :=
  mem_gr_of_map_mem (𝒳 := 𝓐.gr) (𝒴 := (𝓑.tensor 𝓐).gr) (bijective_tm_one 𝓐 hB).1
    (fun _ _ h ↦ (inclA 𝓑 𝓐).map_mem h) ha

end Constants

section Restrict

variable {A' : Type*} [Ring A'] [Algebra k A'] {𝓐' : Cdga k A'}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A' V]

omit [IsScalarTower k A W] in
/-- **Restriction of a structure along an injective map.** Let `t` be an `L∞`-algebroid on `𝓥` over
`𝓐'`, let `κ : 𝓐 → 𝓐'` be an injective homomorphism and let `j : 𝓦 → 𝓥` be an injective map of
degree zero which is linear over `κ`. If the brackets and the anchors of `t` on the words of `𝓦`
come from maps `q` and `Q`, then these are the brackets and the anchors of an `L∞`-algebroid on
`𝓦`. -/
theorem LInfAlgebroid.exists_restrict {𝓦 : GrModule 𝓐 W} {𝓥 : GrModule 𝓐' V}
    (κ : CdgaHom 𝓐 𝓐') (hκ : Function.Injective κ.toAlgHom) {j : W →ₗ[k] V}
    (hj : Function.Injective j) (hj' : ∀ i, ∀ x ∈ 𝓦.gr i, j x ∈ 𝓥.gr i)
    (hjs : ∀ (a : A) x, j (a • x) = κ.toAlgHom a • j x) (t : LInfAlgebroid 𝓥)
    {q : GSym 𝓦.gr →ₗ[k] W} {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hq : ∀ c, j (q c) = t.q (GSym.map j hj' c))
    (hQ : ∀ a c, κ.toAlgHom (Q a c) = t.Q (κ.toAlgHom a) (GSym.map j hj' c)) :
    ∃ s : LInfAlgebroid 𝓦, s.q = q ∧ s.Q = Q := by
  have hu (u : ℤˣ) (a : A) : κ.toAlgHom (u • a) = u • κ.toAlgHom a :=
    map_units_smul κ.toAlgHom.toLinearMap u a
  have hins (a : A) (c : GSym 𝓦.gr) : κ.toAlgHom (ins (Q a) Q c) =
      ins (t.Q (κ.toAlgHom a)) t.Q (GSym.map j hj' c) :=
    ins_map j hj' κ.toAlgHom.toLinearMap κ.toAlgHom.toLinearMap (hQ a) hQ c
  exact ⟨{
    q := q
    Q := Q
    isHomog_q := fun i c hc ↦ mem_gr_of_map_mem (𝒳 := 𝓦.gr) hj hj' (by
      rw [hq]; exact t.isHomog_q i _ (map_mem_wt j hj' _ hc))
    q_one := hj (by rw [hq, map_one, t.q_one, map_zero])
    isHomog_Q := fun ha i c hc ↦ mem_gr_of_map_mem (𝒳 := 𝓐.gr) (𝒴 := 𝓐'.gr)
      (f := κ.toAlgHom.toLinearMap) hκ (fun _ _ h ↦ κ.map_mem h) (by
        rw [AlgHom.toLinearMap_apply, hQ]
        exact t.isHomog_Q (κ.map_mem ha) i _ (map_mem_wt j hj' _ hc))
    Q_one := fun a ↦ hκ (by rw [hQ, map_one, t.Q_one, κ.map_d])
    Q_mul := fun ha hb c ↦ hκ (by
      rw [hQ, map_mul, t.Q_mul (κ.map_mem ha) (κ.map_mem hb), map_add, hu, hu, map_mul, map_mul, hQ,
        hQ])
    isLin_Q := fun hb i a ha x c ↦ hκ (by
      rw [hQ, map_mul, map_ι, hjs, t.isLin_Q (κ.map_mem hb) (κ.map_mem ha), hu, smul_eq_mul,
        smul_eq_mul, map_mul κ.toAlgHom, hQ, map_mul (GSym.map j hj'), map_ι])
    leibniz := fun ha hx c ↦ hj (by
      rw [hq, map_mul, map_ι, hjs, t.leibniz (κ.map_mem ha) (hj' _ _ hx), map_add, map_units_smul,
        hjs, hjs, hq, hQ, map_mul (GSym.map j hj'), map_ι, map_sg])
    Q_Q := fun ha c ↦ hκ (by
      rw [map_add, hu, hQ, map_coder j hj' hq, hins, t.Q_Q (κ.map_mem ha), map_zero])
    jacobi := fun c ↦ hj (by rw [hq, map_coder j hj' hq, t.jacobi, map_zero]) }, rfl, rfl⟩

end Restrict

/-- A relation which is bijective in both directions is the graph of a bijection. -/
private theorem exists_equiv_of_rel {S T : Type*} {P : S → Prop} (R : S → T → Prop)
    (h₁ : ∀ s, P s → ∃ t, R s t) (h₂ : ∀ t, ∃ s, P s ∧ R s t)
    (h₃ : ∀ s t t', R s t → R s t' → t = t')
    (h₄ : ∀ s s' t, P s → P s' → R s t → R s' t → s = s') :
    ∃ e : {s // P s} ≃ T, ∀ s, R s.1 (e s) := by
  choose f hf using h₁
  choose g hg using h₂
  exact ⟨⟨fun s ↦ f s.1 s.2, fun t ↦ ⟨g t, (hg t).1⟩,
    fun s ↦ Subtype.ext (h₄ _ _ _ (hg _).1 s.2 (hg _).2 (hf s.1 s.2)),
    fun t ↦ h₃ _ _ _ (hf _ _) (hg t).2⟩, fun s ↦ hf s.1 s.2⟩

section Structures

variable {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} {ℓ : LInfAlgebroid 𝓜.toGrModule}
  {hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x} {p : W →ₗ[A] M}

/-- If `k → 𝓑` is bijective, then every structure over `𝓑` is the scalar extension of a structure on
`𝓦`. -/
theorem StructOver.exists_base (hB : Function.Bijective (algebraMap k B))
    (t : StructOver 𝓑 𝓦 ℓ hℓ p) :
    ∃ s : LInfAlgebroid 𝓦.toGrModule, ((∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) ∧
        ∀ c, t.s.q (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦.toGrModule 1 (s.q c) := by
  have hW := bijective_tmk_one (𝓑 := 𝓑) hB 𝓦.toGrModule
  have hM := bijective_tmk_one (𝓑 := 𝓑) hB 𝓜.toGrModule
  have hA := bijective_tm_one (𝓑 := 𝓑) 𝓐 hB
  let eW := LinearEquiv.ofBijective _ hW
  let eA := LinearEquiv.ofBijective _ hA
  let q : GSym 𝓦.gr →ₗ[k] W :=
    eW.symm.toLinearMap ∘ₗ t.s.q ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap
  let Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
    ((t.s.Q ∘ₗ tm 𝓑 𝓐 1).compl₂ (incS 𝓑 𝓦.toGrModule).toLinearMap).compr₂ eA.symm.toLinearMap
  have hq (c) : tmk 𝓑 𝓦.toGrModule 1 (q c) = t.s.q (incS 𝓑 𝓦.toGrModule c) :=
    eW.apply_symm_apply _
  have hQ (a c) : tm 𝓑 𝓐 1 (Q a c) = t.s.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦.toGrModule c) :=
    eA.apply_symm_apply _
  obtain ⟨s, hsq, hsQ⟩ := LInfAlgebroid.exists_restrict
    (𝓥 := 𝓦.toGrModule.tensor 𝓑) (inclA 𝓑 𝓐) hA.1 hW.1
    (fun _ _ hx ↦ tmk_one_mem hx) (fun _ _ ↦ (ParamExt.one_tm_smul_one_tmk _ _).symm) t.s hq hQ
  rw [← hsq] at hq
  rw [← hsQ] at hQ
  have hp : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i := fun i x hx ↦
    mem_gr_of_map_mem (𝒳 := 𝓜.gr) hM.1 (fun _ _ h ↦ tmk_one_mem h)
      (t.isStrictHom.map_mem i _ (tmk_one_mem hx))
  have hmap (c) : GSym.map _ t.isStrictHom.map_mem (incS 𝓑 𝓦.toGrModule c) =
      incS 𝓑 𝓜.toGrModule (GSym.map _ hp c) :=
    ParamExt.map_incS _ hp (fun _ ↦ rfl) c
  obtain ⟨-, hℓq, hℓQ, -⟩ := ℓ.tensor_spec 𝓑 hℓ
  refine ⟨s, ⟨fun x ↦ hW.1 ?_, hp, fun c ↦ hM.1 ?_, fun a c ↦ hA.1 ?_⟩, fun c ↦ (hq c).symm⟩
  · rw [hq, incS, map_ι, t.q_ι, tensor_d_tmk_one]
  · rw [← hℓq, ← hmap, ← t.isStrictHom.map_q, ← hq, lmap_tmk]
  · rw [hQ, t.isStrictHom.map_Q, hmap, hℓQ]

variable (𝓦 ℓ hℓ p) in
/-- **The structures over constant parameters.** If `k → 𝓑` is bijective, then the structures over
`𝓑` are the `L∞`-algebroids on `𝓦` with the given differential for which `p` is a strict morphism to
`ℓ`. The bijection is the scalar extension: on the words of `𝓦` the brackets of `e s` are those of
`s`. -/
theorem StructOver.exists_equiv (hB : Function.Bijective (algebraMap k B)) :
    ∃ e : {s : LInfAlgebroid 𝓦.toGrModule // (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
        IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p} ≃ StructOver 𝓑 𝓦 ℓ hℓ p,
      ∀ s c, (e s).s.q (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦.toGrModule 1 (s.1.q c) := by
  refine exists_equiv_of_rel (fun (s : LInfAlgebroid 𝓦.toGrModule) (t : StructOver 𝓑 𝓦 ℓ hℓ p) ↦
    ∀ c, t.s.q (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦.toGrModule 1 (s.q c)) (fun s hs ↦ ?_)
    (fun t ↦ t.exists_base hB)
    (fun s t t' h h' ↦ StructOver.ext_incS fun c ↦ (h c).trans (h' c).symm)
    fun s s' t hs hs' h h' ↦ ?_
  · exact ⟨⟨s.tensor 𝓑 hs.1, (s.tensor_spec 𝓑 hs.1).1, hs.2.tensor 𝓑 hs.1 hℓ⟩,
      (s.tensor_spec 𝓑 hs.1).2.1⟩
  · have hq : s.q = s'.q := LinearMap.ext fun c ↦
      (bijective_tmk_one hB 𝓦.toGrModule).1 ((h c).symm.trans (h' c))
    refine LInfAlgebroid.eq_of_q_of_Q hq (LinearMap.ext₂ fun a c ↦ ?_)
    rw [hs.2.map_Q, hs'.2.map_Q]

end Structures

section Comparisons

variable [Algebra ℚ k]
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}

/-- The coalgebra map of an extension `G` of `F` to the words of `𝓑 ⊗ 𝓦`. -/
theorem LInfHom.expo_incS {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'} {F : GSym 𝓦.gr →ₗ[k] W'}
    (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0)
    {G : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦'} (h : ∀ c, G (incS 𝓑 𝓦 c) = tmk 𝓑 𝓦' 1 (F c))
    (c : GSym 𝓦.gr) :
    expo (ℳ := (𝓦'.tensor 𝓑).gr) G (incS 𝓑 𝓦 c) = incS 𝓑 𝓦' (expo (ℳ := 𝓦'.gr) F c) := by
  have e : G ∘ₗ (incS 𝓑 𝓦).toLinearMap = tmk 𝓑 𝓦' 1 ∘ₗ F := LinearMap.ext h
  rw [incS, incS, expo_map, map_expo hF hF1]
  exact congrArg (fun f ↦ expo (ℳ := (𝓦'.tensor 𝓑).gr) f c) e

omit [Algebra ℚ k] in
/-- The coderivation of the scalar extension on the words of `𝓦`. -/
private theorem coder_tensor_incS (c : GSym 𝓦.gr) :
    coder (s.tensor 𝓑 hs).q (incS 𝓑 𝓦.toGrModule c) = incS 𝓑 𝓦.toGrModule (coder s.q c) :=
  (map_coder _ _ (fun c ↦ ((s.tensor_spec 𝓑 hs).2.1 c).symm) c).symm

/-- **The scalar extension of a morphism.** Every `L∞`-morphism from `s` to `s'` extends to the
scalar extensions. -/
theorem LInfHom.exists_of_base (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    ∃ G : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      ∀ c, G.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) := by
  obtain ⟨-, hsq', hsQ', -⟩ := s'.tensor_spec 𝓑 hs'
  have hE (c) : expo (ℳ := (𝓦'.tensor 𝓑).gr) (tmk 𝓑 𝓦'.toGrModule 1 ∘ₗ F.F) c =
      incS 𝓑 𝓦'.toGrModule (expo (ℳ := 𝓦'.gr) F.F c) := (map_expo F.isHomog_F F.F_one _ _ c).symm
  refine LInfHom.exists_of_incS (f := tmk 𝓑 𝓦'.toGrModule 1 ∘ₗ F.F) ?_
    (fun i c hc ↦ tmk_one_mem (F.isHomog_F i c hc)) (fun i a ha x c ↦ ?_) (fun c ↦ ?_) fun a c ↦ ?_
  · rw [LinearMap.comp_apply, F.F_one, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, F.isLin_F ha, zero_mul, Int.negOnePow_zero,
      one_smul, ParamExt.one_tm_smul_one_tmk]
  · rw [hE, hsq', F.map_q, LinearMap.comp_apply]
  · rw [hE, hsQ', F.map_Q]

/-- If `k → 𝓑` is bijective, then every `L∞`-morphism between the scalar extensions is the extension
of an `L∞`-morphism from `s` to `s'`. -/
theorem LInfHom.exists_base (hB : Function.Bijective (algebraMap k B))
    (G : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    ∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      ∀ c, G.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) := by
  have hW' := bijective_tmk_one (𝓑 := 𝓑) hB 𝓦'.toGrModule
  have hA := bijective_tm_one (𝓑 := 𝓑) 𝓐 hB
  obtain ⟨-, hsq, hsQ, -⟩ := s.tensor_spec 𝓑 hs
  obtain ⟨-, hsq', hsQ', -⟩ := s'.tensor_spec 𝓑 hs'
  let e := LinearEquiv.ofBijective _ hW'
  let F : GSym 𝓦.gr →ₗ[k] W' :=
    e.symm.toLinearMap ∘ₗ G.F ∘ₗ (incS 𝓑 𝓦.toGrModule).toLinearMap
  have hF (c) : G.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F c) :=
    (e.apply_symm_apply _).symm
  have hF1 : F 1 = 0 := hW'.1 (by rw [← hF, map_one, G.F_one, map_zero])
  have hFh : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F := fun i c hc ↦
    mem_gr_of_map_mem (𝒳 := 𝓦'.gr) hW'.1 (fun _ _ h ↦ tmk_one_mem h) (by
      rw [← hF]; exact G.isHomog_F i _ (map_mem_wt _ _ _ hc))
  have hE := LInfHom.expo_incS hFh hF1 hF
  refine ⟨⟨F, hF1, hFh, fun i a ha x c ↦ hW'.1 ?_, fun c ↦ hW'.1 ?_, fun a c ↦ hA.1 ?_⟩, hF⟩
  · have ha' : tm 𝓑 𝓐 1 a ∈ (𝓑.tensor 𝓐).gr i := (inclA 𝓑 𝓐).map_mem ha
    rw [← hF, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk, G.isLin_F ha', map_units_smul,
      ← ParamExt.one_tm_smul_one_tmk, ← hF, ParamExt.incS_ι_mul]
  · rw [← hsq', ← hE, G.map_q, coder_tensor_incS, hF]
  · rw [← hsQ, ← hsQ', ← hE, G.map_Q]

variable (hs hs') in
/-- **The morphisms over constant parameters.** If `k → 𝓑` is bijective, then the `L∞`-morphisms
between the scalar extensions are the `L∞`-morphisms from `s` to `s'`. On the words of `𝓦` the
Taylor coefficients of `e F` are those of `F`. -/
theorem LInfHom.exists_equiv (hB : Function.Bijective (algebraMap k B)) :
    ∃ e : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid ≃
        LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      ∀ F c, (e F).F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) := by
  obtain ⟨e, he⟩ := exists_equiv_of_rel (P := fun _ ↦ True)
    (fun (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
      (G : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) ↦
        ∀ c, G.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c))
    (fun F _ ↦ LInfHom.exists_of_base F)
    (fun G ↦ (LInfHom.exists_base hB G).imp fun _ h ↦ ⟨trivial, h⟩)
    (fun F G G' h h' ↦ LInfHom.ext_incS fun c ↦ (h c).trans (h' c).symm)
    fun F F' G _ _ h h' ↦ LInfHom.ext (LinearMap.ext fun c ↦
      (bijective_tmk_one hB 𝓦'.toGrModule).1 ((h c).symm.trans (h' c)))
  exact ⟨(Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm.trans e, fun F ↦ he ⟨F, trivial⟩⟩

/-- If `k → 𝓑` is bijective, then every `L∞`-morphism over `𝓜` extends to the scalar extensions. -/
theorem HomOver.exists_of_base (hB : Function.Bijective (algebraMap k B))
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (hF : ∀ z, p' (F.F z) = p (letter 𝓦.gr z)) :
    ∃ G : HomOver 𝓑 s hs s' hs' 𝓜 p p',
      ∀ c, G.F.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) := by
  obtain ⟨G, hG⟩ := LInfHom.exists_of_base (𝓑 := 𝓑) (hs := hs) (hs' := hs') F
  refine ⟨⟨G, fun z ↦ ?_⟩, hG⟩
  obtain ⟨c, rfl⟩ := (bijective_incS (𝓑 := 𝓑) hB 𝓦.toGrModule).2 z
  rw [hG, ParamExt.incS_letter, lmap_tmk, lmap_tmk, hF]

/-- If `k → 𝓑` is bijective, then every morphism over `𝓑` is the extension of an `L∞`-morphism from
`s` to `s'` over `𝓜`. -/
theorem HomOver.exists_base (hB : Function.Bijective (algebraMap k B))
    (G : HomOver 𝓑 s hs s' hs' 𝓜 p p') :
    ∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      (∀ z, p' (F.F z) = p (letter 𝓦.gr z)) ∧
        ∀ c, G.F.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) := by
  obtain ⟨F, hF⟩ := LInfHom.exists_base hB G.F
  refine ⟨F, fun z ↦ (bijective_tmk_one (𝓑 := 𝓑) hB 𝓜.toGrModule).1 ?_, hF⟩
  have h := G.comp_eq (incS 𝓑 𝓦.toGrModule z)
  rwa [hF, ParamExt.incS_letter, lmap_tmk, lmap_tmk] at h

variable (hs hs' 𝓜 p p') in
/-- **The comparisons over constant parameters.** If `k → 𝓑` is bijective, then the morphisms over
`𝓑` are the `L∞`-morphisms `F` from `s` to `s'` for which the composition with `p'` is `p` in arity
one and zero in the other arities. On the words of `𝓦` the Taylor coefficients of `e F` are those of
`F`. -/
theorem HomOver.exists_equiv (hB : Function.Bijective (algebraMap k B)) :
    ∃ e : {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid //
        ∀ z, p' (F.F z) = p (letter 𝓦.gr z)} ≃ HomOver 𝓑 s hs s' hs' 𝓜 p p',
      ∀ F c, (e F).F.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.1.F c) := by
  refine exists_equiv_of_rel (fun (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
      (G : HomOver 𝓑 s hs s' hs' 𝓜 p p') ↦
    ∀ c, G.F.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c))
    (fun F hF ↦ HomOver.exists_of_base hB F hF) (fun G ↦ G.exists_base hB)
    (fun F G G' h h' ↦ HomOver.ext_incS fun c ↦ (h c).trans (h' c).symm)
    fun F F' G _ _ h h' ↦ LInfHom.ext (LinearMap.ext fun c ↦
      (bijective_tmk_one hB 𝓦'.toGrModule).1 ((h c).symm.trans (h' c)))

end Comparisons

section Vertices

universe u

variable {k A W W' M : Type u} [Field k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- **The vertices of the space of structures.** The vertices of `structSSet` are the
`L∞`-algebroids on `𝓦` whose unary bracket is the differential of `𝓦` and for which `p` is a strict
morphism to `ℓ`. The bijection is the scalar extension to the forms on a point. -/
theorem structSSet_vertices (𝓦 : DGModule 𝓐 W) {𝓜 : DGModule 𝓐 M} (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (p : W →ₗ[A] M) :
    ∃ e : {s : LInfAlgebroid 𝓦.toGrModule // (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
        IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p} ≃
          (structSSet 𝓦 ℓ hℓ p).obj (op ⦋0⦌),
      ∀ s c, (show StructOver (formCdga k 0) 𝓦 ℓ hℓ p from e s).s.q
          (incS (formCdga k 0) 𝓦.toGrModule c) =
        tmk (formCdga k 0) 𝓦.toGrModule 1 (s.1.q c) :=
  StructOver.exists_equiv 𝓦 ℓ hℓ p (bijective_algebraMap_form_zero k)

/-- **The vertices of the space of comparisons.** The vertices of `homSSet` are the `L∞`-morphisms
`F` from `s` to `s'` for which the composition with `p'` is `p` in arity one and zero in the other
arities. The bijection is the scalar extension to the forms on a point. -/
theorem homSSet_vertices [CharZero k] {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x) (𝓜 : DGModule 𝓐 M)
    (p : W →ₗ[A] M) (p' : W' →ₗ[A] M) :
    ∃ e : {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid //
        ∀ z, p' (F.F z) = p (letter 𝓦.gr z)} ≃ (homSSet hs hs' 𝓜 p p').obj (op ⦋0⦌),
      ∀ F c, (show HomOver (formCdga k 0) s hs s' hs' 𝓜 p p' from e F).F.F
          (incS (formCdga k 0) 𝓦.toGrModule c) =
        tmk (formCdga k 0) 𝓦'.toGrModule 1 (F.1.F c) :=
  HomOver.exists_equiv 𝓜 hs hs' p p' (bijective_algebraMap_form_zero k)

end Vertices

end HolFol
