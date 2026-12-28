module

public import HolFol.FreeExtension
public import HolFol.Independence

/-!
# Base change of `L∞`-algebroids

Let `φ : 𝓐 → 𝓐'` be a homomorphism of dg algebras and let `𝓦' = 𝓐' ⊗ 𝓦` be the base change of a
graded module over `𝓐`. An `L∞`-algebroid on `𝓦` does not always extend to `𝓦'`, since its anchor
acts on `𝓐` and not on `𝓐'`. It does if there is an `L∞`-algebroid `t` over `𝓐'` and a strict
morphism `g` over `φ` from `𝓦` to `t`: then the elements of `𝓦` act on `𝓐'` by the anchor of `t`.

* `HolFol.IsBaseChange φ 𝓦 𝓦' j`: the map `j : 𝓦 → 𝓦'` is the base change of `𝓦` along `φ`;
* `HolFol.IsStrictHomOver φ s t g`, defined in `HolFol.Independence`: the map `g` is a strict
  morphism over `φ`;
* `HolFol.LInfAlgebroid.exists_baseChange`: the base change of an `L∞`-algebroid;
* `HolFol.LInfAlgebroid.baseChange_unique`: it is unique, if the induced map to `t` is required to
  be a strict morphism.

The brackets of the base change are constructed in two steps. The brackets of `𝓦` extend to
`𝓐' ⊗ 𝓦`, with the tensor product over `k` (`HolFol.exists_action_bracket`). These brackets descend
to `𝓦'` (`HolFol.GSym.exists_factor_map`), because the brackets of a relation with any elements lie
in the span of the relations (`HolFol.IsStrictHomOver.actMap_ker`). The other axioms are checked on
the generators `j x` (`HolFol.IsLin.eq_zero_of_generators`).

In the paper this is used for the restriction of the global model to an open set, Lemma
`lem:sheafification-global-adapted`, and for the Dolbeault realization of a holomorphic model,
Proposition `prop:holomorphic-dolbeault-realization`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A A' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
variable {𝓐 : Cdga k A} {𝓐' : Cdga k A'}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A' M] [IsScalarTower k A' M]

variable (A') in
/-- The map `a' ⊗ x ↦ a' • j x`. -/
noncomputable abbrev actMap (j : W →ₗ[k] W') : A' ⊗[k] W →ₗ[k] W' := extMap j

/-! ### Linear maps of words which vanish on a kernel -/

section Kernel

variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
variable {𝒳 : ℤ → Submodule k X} {𝒴 : ℤ → Submodule k Y} [Decomposition 𝒳] [Decomposition 𝒴]

variable (𝒳) in
/-- The span of the words which contain a homogeneous letter from the kernel of `π`. -/
def kerIdeal (π : X →ₗ[k] Y) : Submodule k (GSym 𝒳) :=
  Submodule.span k {z | ∃ i, ∃ n ∈ 𝒳 i, π n = 0 ∧ ∃ c, z = ι 𝒳 n * c}

omit [Decomposition 𝒳] in
/-- The span of the words with a letter in the kernel is stable under left multiplication. -/
theorem ι_mul_mem_kerIdeal {π : X →ₗ[k] Y} {i : ℤ} {x : X} (hx : x ∈ 𝒳 i) {z : GSym 𝒳}
    (hz : z ∈ kerIdeal 𝒳 π) : ι 𝒳 x * z ∈ kerIdeal 𝒳 π := by
  induction hz using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | mem z h =>
    obtain ⟨l, n, hn, hn0, c, rfl⟩ := h
    rw [← mul_assoc, ι_mul_ι hx hn, smul_mul_assoc, mul_assoc]
    exact units_smul_mem _ _ (Submodule.subset_span ⟨l, n, hn, hn0, _, rfl⟩)

/-- Left multiplication by a letter on the quotient by the words with a letter in the kernel. -/
private theorem exists_kerIdeal_step (π : X →ₗ[k] Y) :
    ∃ T : X →ₗ[k] Module.End k (GSym 𝒳 ⧸ kerIdeal 𝒳 π), ∀ x c,
      T x ((kerIdeal 𝒳 π).mkQ c) = (kerIdeal 𝒳 π).mkQ (ι 𝒳 x * c) := by
  have h : ∀ x, kerIdeal 𝒳 π ≤ (kerIdeal 𝒳 π).comap (mulι x) := fun x z hz ↦ by
    rw [Submodule.mem_comap, mulι_apply]
    induction x using Decomposition.inductionOn 𝒳 with
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | homogeneous x => exact ι_mul_mem_kerIdeal x.2 hz
    | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  refine ⟨{ toFun := fun x ↦ (kerIdeal 𝒳 π).mapQ _ (mulι x) (h x)
            map_add' := fun x y ↦ Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
            map_smul' := fun r x ↦ Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_) },
    fun x c ↦ rfl⟩
  · change (kerIdeal 𝒳 π).mkQ (mulι (x + y) c) =
      (kerIdeal 𝒳 π).mkQ (mulι x c) + (kerIdeal 𝒳 π).mkQ (mulι y c)
    rw [map_add, LinearMap.add_apply, map_add]
  · change (kerIdeal 𝒳 π).mkQ (mulι (r • x) c) = r • (kerIdeal 𝒳 π).mkQ (mulι x c)
    rw [map_smul, LinearMap.smul_apply, map_smul]

/-- A word with a letter in the kernel lies in the span of those with a homogeneous such letter. -/
theorem ι_mul_mem_kerIdeal_of_ker {π : X →ₗ[k] Y} (hπ : ∀ i, ∀ x ∈ 𝒳 i, π x ∈ 𝒴 i) {n : X}
    (hn : π n = 0) (c : GSym 𝒳) : ι 𝒳 n * c ∈ kerIdeal 𝒳 π := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒳 n, map_sum, Finset.sum_mul]
  refine sum_mem fun i _ ↦ Submodule.subset_span ⟨i, _, (decompose 𝒳 n i).2, ?_, c, rfl⟩
  rw [map_decompose_of_homog hπ, hn, decompose_zero]
  rfl

/-- **Descent of maps of words.** Let `π` be surjective in every degree. A linear map of words which
vanishes on all words with a letter in the kernel of `π` factors through the map of words which is
induced by `π`. -/
theorem GSym.exists_factor_map {π : X →ₗ[k] Y} (hπ : ∀ i, ∀ x ∈ 𝒳 i, π x ∈ 𝒴 i)
    (hs : ∀ i, ∀ y ∈ 𝒴 i, ∃ x ∈ 𝒳 i, π x = y) {f : GSym 𝒳 →ₗ[k] Z}
    (hf : ∀ n, π n = 0 → ∀ c, f (ι 𝒳 n * c) = 0) :
    ∃ f' : GSym 𝒴 →ₗ[k] Z, ∀ c, f' (GSym.map π hπ c) = f c := by
  obtain ⟨T, hT⟩ := exists_kerIdeal_step (𝒳 := 𝒳) π
  have hsurj : Function.Surjective π := fun y ↦ by
    induction y using Decomposition.inductionOn 𝒴 with
    | zero => exact ⟨0, map_zero π⟩
    | homogeneous y =>
      obtain ⟨x, -, hx⟩ := hs _ _ y.2
      exact ⟨x, hx⟩
    | add y y' h h' =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      exact ⟨x + x', map_add π x x'⟩
  have hT₀ : LinearMap.ker π ≤ LinearMap.ker T := fun n hn ↦
    Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ by
      rw [LinearMap.comp_apply, hT, LinearMap.comp_apply, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 (ι_mul_mem_kerIdeal_of_ker hπ hn c))
  let T' := π.liftOfSurjective hsurj ⟨T, hT₀⟩
  have hT' : ∀ x, T' (π x) = T x := fun _ ↦ LinearMap.equivOfSurjective_apply hsurj hT₀
  have hcomm : ∀ i j, ∀ x ∈ 𝒴 i, ∀ y ∈ 𝒴 j, T' x * T' y = (i * j).negOnePow • (T' y * T' x) := by
    intro i j x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := hs i x' hx'
    obtain ⟨y, hy, rfl⟩ := hs j y' hy'
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
    rw [hT', hT', LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hT, hT, hT, hT, ← map_units_smul, ← mul_assoc,
      ι_mul_ι hx hy, smul_mul_assoc, mul_assoc]
  let e : GSym 𝒴 →ₗ[k] GSym 𝒳 ⧸ kerIdeal 𝒳 π := recOn T' hcomm ((kerIdeal 𝒳 π).mkQ 1)
  have he : ∀ c, e (GSym.map π hπ c) = (kerIdeal 𝒳 π).mkQ c :=
    LinearMap.congr_fun (f := e ∘ₗ (GSym.map π hπ).toLinearMap) (hom_ext
      (by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
        exact recOn_one _ _ _)
      fun i x _ c hc ↦ by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
        rw [GSym.map_ι_mul, ← hT, ← hc, ← hT']
        exact recOn_ι_mul _ _ _ _ _)
  have hf' : kerIdeal 𝒳 π ≤ LinearMap.ker f := Submodule.span_le.2 fun z hz ↦ by
    obtain ⟨_, n, -, hn, c, rfl⟩ := hz
    exact hf n hn c
  refine ⟨(kerIdeal 𝒳 π).liftQ f hf' ∘ₗ e, fun c ↦ ?_⟩
  rw [LinearMap.comp_apply, he]
  exact Submodule.liftQ_apply _ _ _

end Kernel

/-! ### Generators -/

section Generators

variable (A') in
/-- The map `a' ⊗ x ↦ a' • j x` as a linear map over `𝓐'`. -/
noncomputable abbrev actLin (j : W →ₗ[k] W') : A' ⊗[k] W →ₗ[A'] W' := extMapA j

theorem actLin_apply (j : W →ₗ[k] W') (u : A' ⊗[k] W) : actLin A' j u = actMap A' j u := rfl

omit [IsScalarTower k A W] in
/-- The map `a' ⊗ x ↦ a' • j x` has degree zero if `j` has degree zero. -/
theorem actLin_mem {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {j : W →ₗ[k] W'}
    (hj : ∀ i, ∀ x ∈ 𝓦.gr i, j x ∈ 𝓦'.gr i) (m : ℤ) (u : A' ⊗[k] W)
    (hu : u ∈ (freeModule 𝓐' 𝓦).gr m) : (actLin A' j).restrictScalars k u ∈ 𝓦'.gr m := by
  change u ∈ Submodule.span k _ at hu
  change actMap A' j u ∈ _
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem u h =>
    obtain ⟨i, l, rfl, a, ha, x, hx, rfl⟩ := h
    exact 𝓦'.smul_mem ha (hj l x hx)

omit [IsScalarTower k A W] in
/-- If the products `a' • j x` span `𝓦'`, then an additive property holds for all elements of `𝓦'`
if it holds for these products with homogeneous `a'` and `x`. -/
theorem actMap_induction (𝓐' : Cdga k A') (𝓦 : GrModule 𝓐 W) {j : W →ₗ[k] W'}
    (hs : Function.Surjective (actMap A' j)) {P : W' → Prop} (zero : P 0)
    (add : ∀ y y', P y → P y' → P (y + y'))
    (smul : ∀ i, ∀ a ∈ 𝓐'.gr i, ∀ l, ∀ x ∈ 𝓦.gr l, P (a • j x)) (y : W') : P y := by
  obtain ⟨u, rfl⟩ := hs y
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv
  | tmul a x =>
    rw [extMap_tmul]
    induction a using Decomposition.inductionOn 𝓐'.gr with
    | zero => rwa [zero_smul]
    | add a b ha hb => rw [add_smul]; exact add _ _ ha hb
    | homogeneous a =>
      induction x using Decomposition.inductionOn 𝓦.gr with
      | zero => rwa [map_zero, smul_zero]
      | add x y hx hy => rw [map_add, smul_add]; exact add _ _ hx hy
      | homogeneous x => exact smul _ _ a.2 _ _ x.2

omit [IsScalarTower k A W] in
/-- **Extensionality on generators.** If the products `a' • j x` span `𝓦'`, then a multilinear map
of words of `𝓦'` is zero if it is zero on the words with letters `j x`. -/
theorem IsLin.eq_zero_of_generators {N : Type*} [AddCommGroup N] [Module k N] [Module A' N]
    {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {j : W →ₗ[k] W'}
    (hs : Function.Surjective (actMap A' j)) (hj : ∀ i, ∀ x ∈ 𝓦.gr i, j x ∈ 𝓦'.gr i) {m : ℤ}
    {f : GSym 𝓦'.gr →ₗ[k] N} (hf : IsLin 𝓦' m f) (h : ∀ c, f (GSym.map j hj c) = 0) : f = 0 := by
  suffices H : ∀ (c : GSym 𝓦'.gr) (m : ℤ) (f : GSym 𝓦'.gr →ₗ[k] N), IsLin 𝓦' m f →
      (∀ c, f (GSym.map j hj c) = 0) → f c = 0 from LinearMap.ext fun c ↦ H c m f hf h
  intro c
  induction c using GSym.induction with
  | one => intro m f _ h; simpa using h 1
  | add c c' hc hc' => intro m f hf h; rw [map_add, hc m f hf h, hc' m f hf h, add_zero]
  | smul r c hc => intro m f hf h; rw [map_smul, hc m f hf h, smul_zero]
  | mul i x _ c hc =>
    intro m f hf h
    refine actMap_induction 𝓐' 𝓦 hs (P := fun x ↦ f (ι 𝓦'.gr x * c) = 0) ?_ ?_ ?_ x
    · rw [map_zero, zero_mul, map_zero]
    · intro y y' hy hy'
      rw [map_add, add_mul, map_add, hy, hy', add_zero]
    · intro l a ha l' y hy
      have h0 := hc _ _ (hf.curry (hj l' y hy)) fun d ↦ by
        rw [GSym.curry_apply, ← GSym.map_ι_mul]
        exact h _
      rw [GSym.curry_apply] at h0
      rw [hf ha, h0, smul_zero, smul_zero]

omit [IsScalarTower k A' W'] in
/-- Two maps of words which satisfy the same Leibniz rule differ by a multilinear map. -/
theorem isLin_sub_of_leibniz {N : Type*} [AddCommGroup N] [Module k N] [Module A' N]
    {𝓦' : GrModule 𝓐' W'} {f₁ f₂ : GSym 𝓦'.gr →ₗ[k] N}
    (h : ∀ i, ∀ a ∈ 𝓐'.gr i, ∀ l, ∀ x ∈ 𝓦'.gr l, ∀ c, ∃ z,
      f₁ (ι 𝓦'.gr (a • x) * c) = i.negOnePow • a • f₁ (ι 𝓦'.gr x * c) + z ∧
        f₂ (ι 𝓦'.gr (a • x) * c) = i.negOnePow • a • f₂ (ι 𝓦'.gr x * c) + z) :
    IsLin 𝓦' 1 (f₁ - f₂) := by
  intro i a ha x c
  rw [one_mul]
  induction x using Decomposition.inductionOn 𝓦'.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | homogeneous x =>
    obtain ⟨z, h₁, h₂⟩ := h i a ha _ x x.2 c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h₁, h₂, smul_sub, smul_sub,
      add_sub_add_right_eq_sub]

end Generators

/-- The map `j : 𝓦 → 𝓦'` is the base change of `𝓦` along `φ`: the map `𝓐' ⊗ 𝓦 → 𝓦'` is surjective,
where the tensor product is over `k`, and its kernel is spanned by the elements
`a' φ(a) ⊗ x - a' ⊗ a x`. This says that `𝓦'` is the tensor product of `𝓐'` and `𝓦` over `𝓐`. -/
structure IsBaseChange (φ : CdgaHom 𝓐 𝓐') (𝓦 : GrModule 𝓐 W) (𝓦' : GrModule 𝓐' W')
    (j : W →ₗ[k] W') : Prop extends IsSemilinear φ 𝓦 𝓦' j where
  surjective : Function.Surjective (actMap A' j)
  ker_le : LinearMap.ker (actMap A' j) ≤ Submodule.span k
    {z | ∃ a' a x, z = (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)}

variable {φ : CdgaHom 𝓐 𝓐'} {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐' W'} {𝓜 : GrModule 𝓐' M}
  {j : W →ₗ[k] W'}

omit [IsScalarTower k A W] in
/-- An additive property holds for all elements of the base change `𝓦'` if it holds for the products
`a • j x`, where `a` is homogeneous. -/
theorem IsBaseChange.induction_smul (hj : IsBaseChange φ 𝓦 𝓦' j) {P : W' → Prop}
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ i, ∀ a ∈ 𝓐'.gr i, ∀ x, P (a • j x)) (y : W') :
    P y :=
  actMap_induction 𝓐' 𝓦 hj.surjective (by simpa using smul 0 0 (zero_mem _) 0) add
    (fun i a ha _ x _ ↦ smul i a ha x) y

omit [IsScalarTower k A W] [Module k M] [IsScalarTower k A' M] in
/-- Two linear maps on the base change are equal if they agree on the elements `j x`. -/
theorem IsBaseChange.linearMap_ext (hj : IsBaseChange φ 𝓦 𝓦' j) {f g : W' →ₗ[A'] M}
    (h : ∀ x, f (j x) = g (j x)) : f = g := LinearMap.ext fun y ↦ by
  induction y using hj.induction_smul with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul i a _ x => rw [map_smul, map_smul, h]

/-! ### The brackets of the base change -/

section Brackets

omit [IsScalarTower k A W] in
/-- The map `𝓐' ⊗ 𝓦 → 𝓦'` is surjective, also as a map over `𝓐'`. -/
theorem IsBaseChange.actLin_surjective (hj : IsBaseChange φ 𝓦 𝓦' j) :
    Function.Surjective (actLin A' j) := hj.surjective

omit [IsScalarTower k A W] in
/-- A semilinear map on `𝓦` vanishes on the relations of the base change. -/
theorem IsBaseChange.actMap_eq_zero (hj : IsBaseChange φ 𝓦 𝓦' j) {g : W →ₗ[k] M}
    (hg : IsSemilinear φ 𝓦 𝓜 g) {n : A' ⊗[k] W} (hn : actMap A' j n = 0) : actMap A' g n = 0 := by
  have h : Submodule.span k {z | ∃ a' a x, z = (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)} ≤
      LinearMap.ker (actMap A' g) := Submodule.span_le.2 fun z hz ↦ by
    obtain ⟨a', a, x, rfl⟩ := hz
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, extMap_tmul, extMap_tmul,
      hg.map_smul, mul_smul, sub_self]
  exact h (hj.ker_le hn)

omit [IsScalarTower k A W] in
/-- The universal property of the base change of modules. -/
theorem IsBaseChange.exists_linearMap (hj : IsBaseChange φ 𝓦 𝓦' j) {g : W →ₗ[k] M}
    (hg : IsSemilinear φ 𝓦 𝓜 g) :
    ∃ p : W' →ₗ[A'] M, ∀ u, p (actLin A' j u) = actLin A' g u :=
  have h : LinearMap.ker (actLin A' j) ≤ LinearMap.ker (actLin A' g) :=
    fun _ hn ↦ hj.actMap_eq_zero hg hn
  ⟨LinearMap.liftOfSurjective hj.actLin_surjective ⟨_, h⟩,
    fun _ ↦ LinearMap.equivOfSurjective_apply hj.actLin_surjective h⟩

omit [IsScalarTower k A W] in
/-- Every homogeneous element of the base change is the image of a homogeneous element of
`𝓐' ⊗ 𝓦`. -/
theorem IsBaseChange.exists_mem_gr (hj : IsBaseChange φ 𝓦 𝓦' j) (i : ℤ) (y : W')
    (hy : y ∈ 𝓦'.gr i) :
    ∃ u ∈ (freeModule 𝓐' 𝓦).gr i, (actLin A' j).restrictScalars k u = y := by
  obtain ⟨u, rfl⟩ := hj.actLin_surjective y
  refine ⟨_, (decompose (freeModule 𝓐' 𝓦).gr u i).2, ?_⟩
  rw [map_decompose_of_homog (actLin_mem (𝓐' := 𝓐') (𝓦 := 𝓦) hj.map_mem)]
  exact decompose_of_mem_same _ hy

/-- The products `a' • (1 ⊗ x)` span `𝓐' ⊗ 𝓦`. -/
theorem actMap_mk_surjective : Function.Surjective (actMap A' (TensorProduct.mk k A' W 1)) := by
  have h : actMap A' (TensorProduct.mk k A' W 1) = LinearMap.id := TensorProduct.ext' fun a x ↦ by
    rw [extMap_tmul, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      LinearMap.id_apply]
  rw [h]
  exact Function.surjective_id

variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {g : W →ₗ[k] M}
  (hg : IsStrictHomOver φ s t g)

omit [IsScalarTower k A W] in
/-- The anchor of `t`, composed with `𝓐' ⊗ 𝓦 → 𝓜`, extends the anchor of `s`. -/
theorem IsStrictHomOver.pullQ_map (a : A) (c : GSym 𝓦.gr) :
    t.pullQ (actLin A' g) (actLin_mem (𝓦 := 𝓦) hg.map_mem) (φ.toAlgHom a)
      (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = φ.toAlgHom (s.Q a c) := by
  rw [hg.map_Q, PreLInfAlgebroid.pullQ_apply]
  exact congrArg (t.Q _) (GSym.map_map_of_eq _ _ _ (fun x ↦ one_smul A' (g x)) c)

variable {q : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A' ⊗[k] W}
  (h1 : ∀ c, q (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = 1 ⊗ₜ s.q c)
  (hl : ∀ {i l a x}, a ∈ 𝓐'.gr i → x ∈ (freeModule 𝓐' 𝓦).gr l → ∀ c,
    q (ι (freeModule 𝓐' 𝓦).gr (a • x) * c) =
      i.negOnePow • a • q (ι (freeModule 𝓐' 𝓦).gr x * c) +
        t.pullQ (actLin A' g) (actLin_mem hg.map_mem) a
          (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) l c) • x)

omit [IsScalarTower k A W] in
include hl in
/-- The bracket with a fixed element of the kernel is multilinear in the other letters. -/
theorem IsStrictHomOver.isLin_curry_ker (j : W →ₗ[k] W') {l : ℤ} {n : A' ⊗[k] W}
    (hn : n ∈ (freeModule 𝓐' 𝓦).gr l) (hn0 : actMap A' g n = 0) :
    IsLin (freeModule 𝓐' 𝓦) (1 + l) (actMap A' j ∘ₗ curry q n) := by
  intro i b hb y c
  have hQ : ∀ m, t.pullQ (actLin A' g) (actLin_mem (𝓦 := 𝓦) hg.map_mem) b
      (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) m (ι (freeModule 𝓐' 𝓦).gr n * c)) = 0 := fun m ↦ by
    rw [sg_ι_mul hn, map_units_smul, PreLInfAlgebroid.pullQ_apply, GSym.map_ι_mul,
      LinearMap.restrictScalars_apply, actLin_apply, hn0, map_zero, zero_mul, map_zero, smul_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, GSym.curry_apply, GSym.curry_apply]
  induction y using Decomposition.inductionOn (freeModule 𝓐' 𝓦).gr with
  | zero => simp
  | add y y' hy hy' => simp only [smul_add, map_add, add_mul, mul_add, hy, hy']
  | @homogeneous m y =>
    rw [← mul_assoc, ι_mul_ι hn ((freeModule 𝓐' 𝓦).smul_mem hb y.2), smul_mul_assoc,
      map_units_smul, map_units_smul, mul_assoc, hl hb y.2, hQ, zero_smul, add_zero,
      map_units_smul, extMap_smul, ← mul_assoc (ι (freeModule 𝓐' 𝓦).gr n), ι_mul_ι hn y.2,
      smul_mul_assoc, map_units_smul, map_units_smul, mul_assoc, smul_comm b, negOnePow_smul_smul,
      negOnePow_smul_smul]
    congr 1; sign

omit [IsScalarTower k A W] in
include h1 hl in
/-- The brackets of a relation `φ a ⊗ x - 1 ⊗ a x` with elements of `𝓦` lie in the kernel. -/
theorem IsStrictHomOver.actMap_relation_map (hj : IsSemilinear φ 𝓦 𝓦' j) {i l : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) {x : W} (hx : x ∈ 𝓦.gr l) (c : GSym 𝓦.gr) :
    actMap A' j (q (ι (freeModule 𝓐' 𝓦).gr (φ.toAlgHom a ⊗ₜ x - 1 ⊗ₜ (a • x)) *
      GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c)) = 0 := by
  let P := GSym.map (TensorProduct.mk k A' W 1) (one_tmul_mem_freeModule (𝓐' := 𝓐') (𝓦 := 𝓦))
  have hP : ∀ y, ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ y) * P c = P (ι 𝓦.gr y * c) := fun y ↦
    (GSym.map_ι_mul (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule y c).symm
  have hx1 : (1 : A') ⊗ₜ[k] x ∈ (freeModule 𝓐' 𝓦).gr l := one_tmul_mem_freeModule l x hx
  have e : φ.toAlgHom a ⊗ₜ[k] x = φ.toAlgHom a • ((1 : A') ⊗ₜ[k] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hQ := hg.pullQ_map a (sg (GSym.gr 𝓦.gr) l c)
  rw [map_sg] at hQ
  change actMap A' j (q (_ * P c)) = 0
  rw [map_sub, sub_mul, map_sub, map_sub, e, hl (φ.map_mem ha) hx1, hQ, hP, hP, h1, h1,
    s.leibniz ha hx, map_add, map_units_smul, extMap_smul, extMap_smul, extMap_tmul,
    extMap_tmul, extMap_tmul, one_smul, one_smul, one_smul, map_add, map_units_smul,
    hj.map_smul, hj.map_smul, sub_self]

omit [IsScalarTower k A W] in
include h1 hl in
/-- The brackets with a letter in the kernel of `𝓐' ⊗ 𝓦 → 𝓦'` lie in this kernel. -/
theorem IsStrictHomOver.actMap_ker (hj : IsBaseChange φ 𝓦 𝓦' j) {n : A' ⊗[k] W}
    (hn : actMap A' j n = 0) (c : GSym (freeModule 𝓐' 𝓦).gr) :
    actMap A' j (q (ι (freeModule 𝓐' 𝓦).gr n * c)) = 0 := by
  let F : A' ⊗[k] W →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] W' := (curry q).compr₂ (actMap A' j)
  have hF : ∀ n, F n = actMap A' j ∘ₗ curry q n := fun _ ↦ rfl
  -- the relations with `a' = 1`
  have h₀ : ∀ {i l a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr l →
      F (φ.toAlgHom a ⊗ₜ x - 1 ⊗ₜ (a • x)) = 0 := fun {i l a x} ha hx ↦ by
    have hm : φ.toAlgHom a ⊗ₜ x - 1 ⊗ₜ (a • x) ∈ (freeModule 𝓐' 𝓦).gr (i + l) :=
      sub_mem (tmul_mem_freeModule (φ.map_mem ha) hx)
        (one_tmul_mem_freeModule _ _ (𝓦.smul_mem ha hx))
    have h0 : actMap A' g (φ.toAlgHom a ⊗ₜ x - 1 ⊗ₜ (a • x)) = 0 := by
      rw [map_sub, extMap_tmul, extMap_tmul, hg.map_smul, one_smul, sub_self]
    rw [hF]
    exact (hg.isLin_curry_ker hl j hm h0).eq_zero_of_generators actMap_mk_surjective
      one_tmul_mem_freeModule fun d ↦ hg.actMap_relation_map h1 hl hj.toIsSemilinear ha hx d
  -- all relations
  have h₁ : ∀ a' a x, F ((a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)) = 0 := fun a' a x ↦ by
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x y hx hy =>
      rw [smul_add, tmul_add, tmul_add, add_sub_add_comm, map_add, hx, hy, add_zero]
    | @homogeneous l x =>
      induction a using Decomposition.inductionOn 𝓐.gr with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, mul_add, add_smul, tmul_add, add_tmul, add_sub_add_comm, map_add, ha, hb,
          add_zero]
      | @homogeneous i a =>
        induction a' using Decomposition.inductionOn 𝓐'.gr with
        | zero => simp
        | add b b' hb hb' =>
          rw [add_mul, add_tmul, add_tmul, add_sub_add_comm, map_add, hb, hb', add_zero]
        | @homogeneous i' b =>
          have e : ((b : A') * φ.toAlgHom a) ⊗ₜ[k] (x : W) - (b : A') ⊗ₜ[k] ((a : A) • (x : W)) =
              (b : A') • (φ.toAlgHom a ⊗ₜ[k] (x : W) - 1 ⊗ₜ[k] ((a : A) • (x : W))) := by
            rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
              smul_eq_mul, mul_one]
          have hm : φ.toAlgHom a ⊗ₜ[k] (x : W) - 1 ⊗ₜ[k] ((a : A) • (x : W)) ∈
              (freeModule 𝓐' 𝓦).gr (i + l) :=
            sub_mem (tmul_mem_freeModule (φ.map_mem a.2) x.2)
              (one_tmul_mem_freeModule _ _ (𝓦.smul_mem a.2 x.2))
          have hπ : actMap A' j (φ.toAlgHom a ⊗ₜ[k] (x : W) - 1 ⊗ₜ[k] ((a : A) • (x : W))) = 0 := by
            rw [map_sub, extMap_tmul, extMap_tmul, hj.map_smul, one_smul, sub_self]
          refine LinearMap.ext fun c ↦ ?_
          have h := LinearMap.congr_fun (h₀ a.2 x.2) c
          change actMap A' j (q (ι (freeModule 𝓐' 𝓦).gr _ * c)) = 0 at h
          change actMap A' j (q (ι (freeModule 𝓐' 𝓦).gr _ * c)) = 0
          rw [e, hl b.2 hm, map_add, map_units_smul, extMap_smul, extMap_smul, h, hπ, smul_zero,
            smul_zero, smul_zero, add_zero]
  have h : Submodule.span k {z | ∃ a' a x, z = (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)} ≤
      LinearMap.ker F := Submodule.span_le.2 fun z hz ↦ by
    obtain ⟨a', a, x, rfl⟩ := hz
    exact h₁ a' a x
  exact LinearMap.congr_fun (h (hj.ker_le hn)) c

end Brackets

omit [IsScalarTower k A W] in
/-- The brackets of `s` extend to the base change of `𝓦`, with the anchor of `t`. -/
theorem IsBaseChange.exists_bracket (hj : IsBaseChange φ 𝓦 𝓦' j) {s : PreLInfAlgebroid 𝓦}
    {t : PreLInfAlgebroid 𝓜} {g : W →ₗ[k] M} (hg : IsStrictHomOver φ s t g) {p : W' →ₗ[A'] M}
    (hp : ∀ i, ∀ x ∈ 𝓦'.gr i, p.restrictScalars k x ∈ 𝓜.gr i)
    (hpg : ∀ u, p (actLin A' j u) = actLin A' g u) :
    ∃ q : GSym 𝓦'.gr →ₗ[k] W', IsHomog (GSym.gr 𝓦'.gr) 𝓦'.gr 1 q ∧ q 1 = 0 ∧
      (∀ c, q (GSym.map j hj.map_mem c) = j (s.q c)) ∧
      ∀ {i l a x}, a ∈ 𝓐'.gr i → x ∈ 𝓦'.gr l → ∀ c, q (ι 𝓦'.gr (a • x) * c) =
        i.negOnePow • a • q (ι 𝓦'.gr x * c) + t.pullQ p hp a (sg (GSym.gr 𝓦'.gr) l c) • x := by
  obtain ⟨r, hr, hr1, h1, hl⟩ := exists_action_bracket s.isHomog_q s.q_one
    (Q := t.pullQ (actLin A' g) (actLin_mem (𝓦 := 𝓦) hg.map_mem)) (t.isHomog_pullQ _ _)
    (fun ha hb c ↦ t.Q_mul ha hb _) (t.isLin_pullQ _ _)
  let R := GSym.map ((actLin A' j).restrictScalars k) (actLin_mem (𝓦 := 𝓦) hj.map_mem)
  have hR : Function.Surjective R := GSym.map_surjective_of_gr _ hj.exists_mem_gr
  have hR0 : ∀ i, ∀ c ∈ GSym.gr (freeModule 𝓐' 𝓦).gr i, R c ∈ GSym.gr 𝓦'.gr i :=
    fun i c hc ↦ map_mem_wt _ _ _ hc
  obtain ⟨q, hq⟩ := GSym.exists_factor_map (actLin_mem (𝓦 := 𝓦) hj.map_mem) hj.exists_mem_gr
    (f := actMap A' j ∘ₗ r) fun n hn c ↦ hg.actMap_ker h1 hl hj hn c
  change ∀ c, q (R c) = actMap A' j (r c) at hq
  have hRι : ∀ u c, R (ι (freeModule 𝓐' 𝓦).gr u * c) = ι 𝓦'.gr (actMap A' j u) * R c :=
    fun u c ↦ GSym.map_ι_mul _ _ u c
  refine ⟨q, fun i c hc ↦ ?_, ?_, fun c ↦ ?_, fun {i l a x} ha hx c ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := hR c
    have e := map_decompose_of_homog hR0 d i
    rw [decompose_of_mem_same _ hc] at e
    rw [← e, hq]
    exact actLin_mem hj.map_mem _ _ (hr i _ (decompose (GSym.gr (freeModule 𝓐' 𝓦).gr) d i).2)
  · rw [← map_one R, hq, hr1, map_zero]
  · rw [← GSym.map_map_of_eq one_tmul_mem_freeModule (actLin_mem (𝓦 := 𝓦) hj.map_mem) hj.map_mem
      (fun x ↦ one_smul A' (j x)) c]
    refine (hq _).trans ?_
    rw [h1, extMap_tmul, one_smul]
  · obtain ⟨d, rfl⟩ := hR c
    obtain ⟨u, hu, rfl⟩ := hj.exists_mem_gr l x hx
    change q (ι 𝓦'.gr (a • actMap A' j u) * R d) = i.negOnePow • a •
      q (ι 𝓦'.gr (actMap A' j u) * R d) + _ • actMap A' j u
    have hQ : t.pullQ p hp a (sg (GSym.gr 𝓦'.gr) l (R d)) =
        t.pullQ (actLin A' g) (actLin_mem (𝓦 := 𝓦) hg.map_mem) a
          (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) l d) := by
      rw [← map_sg]
      exact congrArg (t.Q a) (GSym.map_map_of_eq _ _ _ hpg _)
    rw [← extMap_smul, ← hRι, ← hRι, hq, hq, hl ha hu, map_add, map_units_smul, extMap_smul,
      extMap_smul, hQ]

omit [IsScalarTower k A W] in
/-- **Base change of an `L∞`-algebroid.** Let `g` be a strict morphism over `φ` from `s` to an
`L∞`-algebroid `t` over `𝓐'`, and let `𝓦'` be the base change of `𝓦`. Then there is an
`L∞`-algebroid `s'` on `𝓦'` for which `j` is a strict morphism over `φ`, and the linear map
`p' : 𝓦' → 𝓜` with `p' ∘ j = g` is a strict morphism from `s'` to `t`. -/
theorem LInfAlgebroid.exists_baseChange (hj : IsBaseChange φ 𝓦 𝓦' j) (s : LInfAlgebroid 𝓦)
    (t : LInfAlgebroid 𝓜) {g : W →ₗ[k] M}
    (hg : IsStrictHomOver φ s.toPreLInfAlgebroid t.toPreLInfAlgebroid g) :
    ∃ (s' : LInfAlgebroid 𝓦') (p' : W' →ₗ[A'] M), (∀ x, p' (j x) = g x) ∧
      IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j ∧
      IsStrictHom s'.toPreLInfAlgebroid t.toPreLInfAlgebroid p' := by
  obtain ⟨p, hpg⟩ := hj.exists_linearMap hg.toIsSemilinear
  have hp : ∀ i, ∀ x ∈ 𝓦'.gr i, p.restrictScalars k x ∈ 𝓜.gr i := fun i x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := hj.exists_mem_gr i x hx
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, hpg]
    exact actLin_mem hg.map_mem i u hu
  have hpj : ∀ x, p (j x) = g x := fun x ↦ by
    have h := hpg (1 ⊗ₜ x)
    rwa [actLin_apply, actLin_apply, extMap_tmul, extMap_tmul, one_smul, one_smul] at h
  have hmap : ∀ c, GSym.map (p.restrictScalars k) hp (GSym.map j hj.map_mem c) =
      GSym.map g hg.map_mem c := GSym.map_map_of_eq _ _ _ hpj
  obtain ⟨q, hq, hq1, hqj, hl⟩ := hj.exists_bracket hg hp hpg
  have hpq : ∀ c, p (q c) = t.q (GSym.map (p.restrictScalars k) hp c) := by
    refine fun c ↦ sub_eq_zero.1 (LinearMap.congr_fun (IsLin.eq_zero_of_generators hj.surjective
      hj.map_mem (isLin_sub_of_leibniz (f₁ := p.restrictScalars k ∘ₗ q)
        (f₂ := t.q ∘ₗ (GSym.map (p.restrictScalars k) hp).toLinearMap)
        fun i a ha l x hx c ↦ ⟨t.pullQ p hp a (sg (GSym.gr 𝓦'.gr) l c) • p x, ?_, ?_⟩)
      fun c ↦ ?_) c)
    · rw [LinearMap.comp_apply, hl ha hx, map_add, map_units_smul, LinearMap.restrictScalars_apply,
        LinearMap.restrictScalars_apply, map_smul, map_smul]
      rfl
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, GSym.map_ι_mul, GSym.map_ι_mul, PreLInfAlgebroid.pullQ_apply,
        map_sg, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul]
      exact t.leibniz ha (hp l x hx) _
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, hqj, hmap, LinearMap.restrictScalars_apply, hpj, hg.map_q,
        sub_self]
  obtain ⟨s', hs'q, hs'Q⟩ := t.exists_of_pullQ p hp hq hq1 hpq hl
  have hsq : ∀ c, j (s.q c) = s'.q (GSym.map j hj.map_mem c) := fun c ↦ by rw [hs'q, hqj]
  have hjac : s'.q ∘ₗ coder s'.q = 0 := s'.isLin_jacobiator.eq_zero_of_generators hj.surjective
    hj.map_mem fun c ↦ by
      rw [LinearMap.comp_apply, ← map_coder j hj.map_mem hsq, ← hsq, s.jacobi, map_zero]
  refine ⟨{ s' with jacobi := LinearMap.congr_fun hjac }, p, hpj,
    { hj.toIsSemilinear with
      map_q := hsq
      map_Q := fun a c ↦ ?_ }, ⟨hp, fun c ↦ ?_, fun a c ↦ ?_⟩⟩
  · change _ = s'.Q _ _
    rw [hs'Q, PreLInfAlgebroid.pullQ_apply, hmap, hg.map_Q]
  · change p (s'.q c) = _
    rw [hs'q, hpq]
  · change s'.Q a c = _
    rw [hs'Q, PreLInfAlgebroid.pullQ_apply]

omit [IsScalarTower k A W] in
/-- **Uniqueness of the base change.** There is at most one `L∞`-algebroid on `𝓦'` for which `j` is
a strict morphism over `φ` and the linear map `𝓦' → 𝓜` with given values on the elements `j x` is a
strict morphism to `t`. The condition on `t` cannot be omitted, because the brackets of `𝓦` do not
determine how the elements of `𝓦` act on `𝓐'`. -/
theorem LInfAlgebroid.baseChange_unique (hj : IsBaseChange φ 𝓦 𝓦' j) {s : LInfAlgebroid 𝓦}
    {t : LInfAlgebroid 𝓜} {s₁ s₂ : LInfAlgebroid 𝓦'} {p₁ p₂ : W' →ₗ[A'] M}
    (hp : ∀ x, p₁ (j x) = p₂ (j x))
    (h₁ : IsStrictHomOver φ s.toPreLInfAlgebroid s₁.toPreLInfAlgebroid j)
    (h₂ : IsStrictHomOver φ s.toPreLInfAlgebroid s₂.toPreLInfAlgebroid j)
    (h₁' : IsStrictHom s₁.toPreLInfAlgebroid t.toPreLInfAlgebroid p₁)
    (h₂' : IsStrictHom s₂.toPreLInfAlgebroid t.toPreLInfAlgebroid p₂) : s₁ = s₂ := by
  obtain rfl : p₁ = p₂ := hj.linearMap_ext hp
  have hQ : s₁.Q = s₂.Q := LinearMap.ext fun a ↦ LinearMap.ext fun c ↦ by
    rw [h₁'.map_Q, h₂'.map_Q]
  refine LInfAlgebroid.eq_of_q_of_Q (sub_eq_zero.1 ?_) hQ
  refine IsLin.eq_zero_of_generators hj.surjective hj.map_mem (isLin_sub_of_leibniz
    fun i a ha l x hx c ↦ ⟨_, s₁.leibniz ha hx c, ?_⟩) fun c ↦ ?_
  · rw [hQ]
    exact s₂.leibniz ha hx c
  · rw [LinearMap.sub_apply, ← h₁.map_q, ← h₂.map_q, sub_self]

omit [IsScalarTower k A W] in
/-- If the unary bracket of `s` is the differential of a dg module and `j` commutes with the
differentials, then the unary bracket of the base change is the differential of `𝓦'`. -/
theorem IsStrictHomOver.q_ι_eq_d {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐' W'}
    (hj : IsBaseChange φ 𝓦.toGrModule 𝓦'.toGrModule j) (hd : ∀ x, j (𝓦.d x) = 𝓦'.d (j x))
    {s : LInfAlgebroid 𝓦.toGrModule} {s' : LInfAlgebroid 𝓦'.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (h : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j) (y : W') :
    s'.q (ι 𝓦'.gr y) = 𝓦'.d y := by
  induction y using actMap_induction 𝓐' 𝓦.toGrModule hj.surjective with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | smul i a ha l x hx =>
    have h1 := s'.leibniz ha (hj.map_mem l x hx) 1
    have h2 : s'.q (ι 𝓦'.gr (j x)) = 𝓦'.d (j x) := by
      rw [← map_ι j hj.map_mem, ← h.map_q, hs, hd]
    rw [mul_one, mul_one, sg_one, s'.Q_one, h2] at h1
    rw [h1, 𝓦'.d_smul ha, add_comm]

end HolFol
