module

public import HolFol.Points

/-!
# The contraction of a simplex to a vertex

Let the ground ring `k` contain the rational numbers. Then the dg algebra of polynomial forms on the
simplex `Δ ^ n` is contractible: for every vertex `i` there is an operator `h` of degree `-1` with
`d h + h d = 1 - e`, where `e` replaces a form by its value at the vertex `i`
(`HolFol.vertexHomotopy`, `HolFol.vertexHomotopy_d_add`). For the vertex `0`, where
`t₁ = ⋯ = tₙ = 0`, it is the contraction with the Euler vector field, divided by the number of
letters of a word in the letters `tᵢ` and `dtᵢ` (`HolFol.formHomotopy`). For the vertex `i` this
operator is conjugated by the exchange of the vertices `0` and `i`.

An operator of degree `-1` on an algebra `𝓑` of parameters extends to `𝓑 ⊗ 𝓦` (`HolFol.hmap`), and a
homotopy between two homomorphisms of algebras of parameters extends to a homotopy between the
induced maps (`HolFol.hmap_d_add`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

namespace GSym

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 : ℤ → Submodule k W}

variable [Decomposition 𝒲]

/-- If `δ` has degree one and `ε` has degree `-1`, and `δ ε + ε δ` is the identity on letters, then
the same expression for the derivations is multiplication by the number of letters. -/
theorem der_der_add_der_der {δ ε : W →ₗ[k] W} (hδ : IsHomog 𝒲 𝒲 1 δ) (hε : IsHomog 𝒲 𝒲 (-1) ε)
    (h : ∀ x, δ (ε x) + ε (δ x) = x) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    der δ (der ε c) + der ε (der δ c) = n • c := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, map_add, map_add, smul_add, ← ha, ← hb]; abel
  | smul r a _ ha => rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ha, smul_comm]
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    induction hl with
    | one => simp
    | @cons i x hx l c _ ih =>
      have e : (l.length + 1) • (ι 𝒲 x * c) = ι 𝒲 x * (der δ (der ε c) + der ε (der δ c)) +
          (ι 𝒲 (δ (ε x)) * c + ι 𝒲 (ε (δ x)) * c) := by
        rw [ih, ← add_mul, ← map_add, h, mul_smul_comm, succ_nsmul]
      have h₁ : (1 * (i + -1)).negOnePow = -i.negOnePow := by
        rw [one_mul, ← sub_eq_add_neg, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
      have h₂ : (-1 * i).negOnePow = i.negOnePow := by rw [neg_one_mul, Int.negOnePow_neg]
      have h₃ : (-1 * (i + 1)).negOnePow = -i.negOnePow := by
        rw [neg_one_mul, Int.negOnePow_neg, Int.negOnePow_succ]
      have h₄ (y : GSym 𝒲) : i.negOnePow • i.negOnePow • y = y := by
        rw [smul_smul, Int.units_mul_self, one_smul]
      rw [der_ι_mul hε hx, der_ι_mul hδ hx, map_add, map_add, map_units_smul, map_units_smul,
        der_ι_mul hδ (hε _ _ hx), der_ι_mul hδ hx, der_ι_mul hε (hδ _ _ hx), der_ι_mul hε hx,
        h₁, h₂, h₃, one_mul, List.length_cons, e]
      simp only [smul_add, mul_add, h₄, Units.neg_smul]
      abel

end GSym

section Forms

variable (k : Type*) [CommRing k]

/-- The pullback along a composition of maps of the vertices. -/
theorem formMap_formMap {l m n : ℕ} (g : Fin (m + 1) → Fin (n + 1))
    (f : Fin (l + 1) → Fin (m + 1)) (c : Form k n) :
    (formMap k f).toAlgHom ((formMap k g).toAlgHom c) = (formMap k (g ∘ f)).toAlgHom c := by
  rw [formMap_comp]
  rfl

private theorem formMap_swap_swap (n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    (formMap k (Equiv.swap 0 i)).toAlgHom ((formMap k (Equiv.swap 0 i)).toAlgHom c) = c := by
  have e : ⇑(Equiv.swap 0 i) ∘ ⇑(Equiv.swap 0 i) = id :=
    funext fun j ↦ Equiv.swap_apply_self 0 i j
  rw [formMap_formMap, e, formMap_id]
  rfl

/-- The operator `dtᵢ ↦ tᵢ`, `tᵢ ↦ 0` on letters. -/
def formE (n : ℕ) : FormLetter k n →ₗ[k] FormLetter k n :=
  LinearMap.inl k (Fin n → k) (Fin n → k) ∘ₗ LinearMap.snd k (Fin n → k) (Fin n → k)

theorem isHomog_formE (n : ℕ) : IsHomog (formGr k n) (formGr k n) (-1) (formE k n) := by
  intro i x hx
  by_cases h1 : i = 1
  · subst h1
    exact (mem_formGr_zero k).2 rfl
  have h : formE k n x = 0 := by
    by_cases h0 : i = 0
    · subst h0
      exact Prod.ext ((mem_formGr_zero k).1 hx) rfl
    · rw [eq_zero_of_mem_formGr k h0 h1 hx, map_zero]
  rw [h]
  exact zero_mem _

theorem formD_formE_add (n : ℕ) (x : FormLetter k n) :
    formD k n (formE k n x) + formE k n (formD k n x) = x :=
  Prod.ext (zero_add x.1) (add_zero x.2)

variable [Algebra ℚ k]

/-- The contraction of polynomial forms on the simplex to the vertex with `t₁ = ⋯ = tₙ = 0`: on
products of `m ≥ 1` letters `tᵢ` and `dtᵢ` it is the derivation `dtᵢ ↦ tᵢ`, `tᵢ ↦ 0`, divided
by `m`. -/
noncomputable def formHomotopy (n : ℕ) : Form k n →ₗ[k] Form k n :=
  GSym.glue fun m ↦ algebraMap ℚ k (m : ℚ)⁻¹ • der (formE k n)

theorem formHomotopy_apply {n m : ℕ} {c : Form k n} (hc : c ∈ ar (formGr k n) m) :
    formHomotopy k n c = algebraMap ℚ k (m : ℚ)⁻¹ • der (formE k n) c :=
  GSym.glue_apply _ hc

theorem isHomog_formHomotopy (n : ℕ) :
    IsHomog (formCdga k n).gr (formCdga k n).gr (-1) (formHomotopy k n) := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [formHomotopy_apply k (hl.mem_wt _)]
    exact Submodule.smul_mem _ _ (isHomog_der (isHomog_formE k n) _ _ (hl.mem_wt _))

theorem formHomotopy_one (n : ℕ) : formHomotopy k n 1 = 0 := by
  rw [formHomotopy_apply k (one_mem_wt _), der_one, smul_zero]

/-- The operator `d h + h d` is the difference of the identity and the evaluation at the vertex. -/
theorem formHomotopy_d_add (n : ℕ) (c : Form k n) :
    (formCdga k n).d (formHomotopy k n c) + formHomotopy k n ((formCdga k n).d c) =
      c - algebraMap k (Form k n) (counit (formGr k n) c) := by
  refine LinearMap.congr_fun (f := (formCdga k n).d ∘ₗ formHomotopy k n +
    formHomotopy k n ∘ₗ (formCdga k n).d) (g := .id - Algebra.linearMap k (Form k n) ∘ₗ
      counit (formGr k n)) (hom_ext_ar fun m c hc ↦ ?_) c
  have hd : (formCdga k n).d c ∈ ar (formGr k n) m := der_mem_ar _ hc
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Algebra.linearMap_apply]
  rw [formHomotopy_apply k hc, formHomotopy_apply k hd, map_smul, ← smul_add]
  refine (congrArg _ (der_der_add_der_der (isHomog_formD k n) (isHomog_formE k n)
    (formD_formE_add k n) hc)).trans ?_
  obtain rfl | hm := eq_or_ne m 0
  · rw [zero_smul, smul_zero, eq_comm, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
    exact eq_counit_smul_one hc
  · rw [counit_eq_zero_of_mem_ar hm hc, map_zero, sub_zero, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      ← map_natCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm), map_one,
      one_smul]

theorem counit_formHomotopy (n : ℕ) (c : Form k n) :
    counit (formGr k n) (formHomotopy k n c) = 0 := by
  refine LinearMap.congr_fun (f := counit (formGr k n) ∘ₗ formHomotopy k n) (g := 0)
    (hom_ext_ar fun m c hc ↦ ?_) c
  rw [LinearMap.comp_apply, formHomotopy_apply k hc, map_smul, LinearMap.zero_apply]
  obtain rfl | hm := eq_or_ne m 0
  · rw [Nat.cast_zero, inv_zero, map_zero, zero_smul]
  · rw [counit_eq_zero_of_mem_ar hm (der_mem_ar _ hc), smul_zero]

omit [Algebra ℚ k] in
/-- The pullback along the constant map to the first vertex is the evaluation at this vertex. -/
theorem formMap_const_zero {m n : ℕ} (c : Form k n) :
    (formMap k fun _ : Fin (m + 1) ↦ (0 : Fin (n + 1))).toAlgHom c =
      algebraMap k (Form k m) (counit (formGr k n) c) := by
  let φ := formMap k fun _ : Fin (m + 1) ↦ (0 : Fin (n + 1))
  have h (j : Fin n) : φ.toAlgHom (ι (formGr k n) (Pi.single j 1, 0)) = 0 := by
    rw [← coordForm_succ, formMap_coordForm, Finset.filter_false_of_mem, Finset.sum_empty]
    exact fun _ _ ↦ (Fin.succ_ne_zero j).symm
  have hι : φ.toAlgHom.toLinearMap ∘ₗ ι (formGr k n) = 0 := by
    refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    · exact h j
    · change φ.toAlgHom (ι (formGr k n) (0, Pi.single j 1)) = 0
      rw [← formCdga_d_ι, φ.map_d, h, map_zero]
  refine LinearMap.congr_fun (f := φ.toAlgHom.toLinearMap)
    (g := Algebra.linearMap k (Form k m) ∘ₗ counit (formGr k n))
    (hom_ext (by simp) fun i x _ c _ ↦ ?_) c
  rw [LinearMap.comp_apply, counit_ι_mul, map_zero, AlgHom.toLinearMap_apply, map_mul]
  exact (congrArg (· * _) (LinearMap.congr_fun hι x)).trans (zero_mul _)

/-- The contraction of the polynomial forms on `Δ ^ n` to the vertex `i`: the operator
`HolFol.formHomotopy`, which is the contraction to the vertex `0`, conjugated by the exchange of the
vertices `0` and `i`. -/
noncomputable def vertexHomotopy (n : ℕ) (i : Fin (n + 1)) : Form k n →ₗ[k] Form k n :=
  (formMap k (Equiv.swap 0 i)).toAlgHom.toLinearMap ∘ₗ formHomotopy k n ∘ₗ
    (formMap k (Equiv.swap 0 i)).toAlgHom.toLinearMap

theorem vertexHomotopy_apply (n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    vertexHomotopy k n i c = (formMap k (Equiv.swap 0 i)).toAlgHom
      (formHomotopy k n ((formMap k (Equiv.swap 0 i)).toAlgHom c)) := rfl

/-- The contraction to a vertex has degree `-1`. -/
theorem isHomog_vertexHomotopy (n : ℕ) (i : Fin (n + 1)) :
    IsHomog (formCdga k n).gr (formCdga k n).gr (-1) (vertexHomotopy k n i) := fun _ _ hc ↦
  (formMap k _).map_mem (isHomog_formHomotopy k n _ _ ((formMap k _).map_mem hc))

/-- The contraction to a vertex is zero on the constants. -/
theorem vertexHomotopy_one (n : ℕ) (i : Fin (n + 1)) : vertexHomotopy k n i 1 = 0 := by
  rw [vertexHomotopy_apply, map_one (formMap k _).toAlgHom, formHomotopy_one, map_zero]

/-- The forms in the image of the contraction to a vertex vanish at this vertex. -/
theorem formVertex_vertexHomotopy (n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    (formVertex k n i).toAlgHom (vertexHomotopy k n i c) = 0 := by
  have e : ⇑(Equiv.swap 0 i) ∘ (fun _ : Fin 1 ↦ i) = fun _ ↦ 0 :=
    funext fun _ ↦ Equiv.swap_apply_right 0 i
  refine (bijective_algebraMap_form_zero k).1 ?_
  rw [algebraMap_formVertex, vertexHomotopy_apply, formMap_formMap, e, formMap_const_zero,
    counit_formHomotopy]

/-- **The homotopy formula.** If `h` is the contraction to the vertex `i`, then `d h + h d` is the
difference of the identity and of the operator which replaces a form by its value at `i`. -/
theorem vertexHomotopy_d_add (n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    (formCdga k n).d (vertexHomotopy k n i c) + vertexHomotopy k n i ((formCdga k n).d c) =
      c - algebraMap k (Form k n) ((formVertex k n i).toAlgHom c) := by
  have e : ⇑(Equiv.swap 0 i) ∘ (fun _ : Fin (n + 1) ↦ (0 : Fin (n + 1))) ∘ ⇑(Equiv.swap 0 i) =
      fun _ ↦ i := funext fun _ ↦ Equiv.swap_apply_left 0 i
  rw [vertexHomotopy_apply, vertexHomotopy_apply, ← (formMap k _).map_d, (formMap k _).map_d c,
    ← map_add, formHomotopy_d_add, map_sub, formMap_swap_swap, ← formMap_const_zero k (m := n),
    formMap_formMap, formMap_formMap, e, formMap_const]

/-- Let `k` contain the rational numbers. The polynomial forms on a simplex are contractible to
every vertex `i`: there is an operator `h` of degree `-1` with `d h + h d = 1 - e`, where `e`
replaces a form by its value at `i`. The forms `h c` vanish at `i`, and `h` vanishes on constants.
-/
theorem exists_formHomotopy (n : ℕ) (i : Fin (n + 1)) : ∃ h : Form k n →ₗ[k] Form k n,
    IsHomog (formCdga k n).gr (formCdga k n).gr (-1) h ∧ h 1 = 0 ∧
      (∀ (m : ℕ) c, (formMap k fun _ : Fin (m + 1) ↦ i).toAlgHom (h c) = 0) ∧
      ∀ c, (formCdga k n).d (h c) + h ((formCdga k n).d c) =
        c - (formMap k fun _ : Fin (n + 1) ↦ i).toAlgHom c :=
  ⟨vertexHomotopy k n i, isHomog_vertexHomotopy k n i, vertexHomotopy_one k n i,
    fun m c ↦ by rw [formMap_const, formVertex_vertexHomotopy, map_zero],
    fun c ↦ by rw [formMap_const, vertexHomotopy_d_add]⟩

end Forms

section Module

variable {k A B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring B']
  [Algebra k B'] {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
variable {W M : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The linear map `b ⊗ x ↦ h b ⊗ x`, for a linear map `h` between algebras of parameters. -/
noncomputable def hmap (𝓦 : GrModule 𝓐 W) (h : B →ₗ[k] B') : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑' 𝓦 :=
  (LinearMap.rTensor W h : B ⊗[k] W →ₗ[k] B' ⊗[k] W)

omit [IsScalarTower k A W] in
theorem hmap_tmk (𝓦 : GrModule 𝓐 W) (h : B →ₗ[k] B') (b : B) (x : W) :
    hmap 𝓦 h (tmk 𝓑 𝓦 b x) = tmk 𝓑' 𝓦 (h b) x := rfl

/-- If `h` has degree `m`, then its extension has degree `m`. -/
theorem isHomog_hmap (𝓦 : GrModule 𝓐 W) {h : B →ₗ[k] B'} {m : ℤ} (hh : IsHomog 𝓑.gr 𝓑'.gr m h) :
    IsHomog (𝓦.tensor 𝓑).gr (𝓦.tensor 𝓑').gr m (hmap 𝓦 h) := fun _ _ hx ↦
  map_mem_of_mem_tmodGr (hmap 𝓦 h) (tmodGr 𝓑' 𝓦 _) (fun _ _ hij b hb x hx ↦ by
    rw [hmap_tmk]; exact tmk_mem_tmodGr (by omega) (hh _ _ hb) hx) hx

/-- The extension of an operator of degree `m` commutes with the elements of `𝓐` up to a sign. -/
theorem hmap_smul (𝓦 : GrModule 𝓐 W) {h : B →ₗ[k] B'} {m : ℤ} (hh : IsHomog 𝓑.gr 𝓑'.gr m h) {i : ℤ}
    {a : A} (ha : a ∈ 𝓐.gr i) (y : TMod 𝓑 𝓦) :
    hmap 𝓦 h (tm 𝓑 𝓐 1 a • y) = (m * i).negOnePow • tm 𝓑' 𝓐 1 a • (hmap 𝓦 h y : TMod 𝓑' 𝓦) := by
  refine LinearMap.congr_fun (f := hmap 𝓦 h ∘ₗ tensorSmulL 𝓑 𝓦 (tm 𝓑 𝓐 1 a))
    (g := (m * i).negOnePow • tensorSmulL 𝓑' 𝓦 (tm 𝓑' 𝓐 1 a) ∘ₗ hmap 𝓦 h)
    (tmk_ext fun j l b hb x _ ↦ ?_) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorSmulL_apply, hmap_tmk]
  rw [tm_smul_tmk ha hb, tm_smul_tmk ha (hh _ _ hb), map_units_smul, hmap_tmk, one_mul, one_mul,
    negOnePow_smul_smul]
  congr 1; sign

/-- A homotopy between two homomorphisms of algebras of parameters extends to a homotopy between the
induced maps of modules. -/
theorem hmap_d_add (𝓦 : DGModule 𝓐 W) {h : B →ₗ[k] B'} (hh : IsHomog 𝓑.gr 𝓑'.gr (-1) h)
    {φ ψ : CdgaHom 𝓑 𝓑'} (hd : ∀ b, 𝓑'.d (h b) + h (𝓑.d b) = φ.toAlgHom b - ψ.toAlgHom b)
    (y : TMod 𝓑 𝓦.toGrModule) :
    (𝓦.tensor 𝓑').d (hmap 𝓦.toGrModule h y) + hmap 𝓦.toGrModule h ((𝓦.tensor 𝓑).d y) =
      bmap 𝓦.toGrModule φ y - bmap 𝓦.toGrModule ψ y := by
  refine LinearMap.congr_fun (f := tmodD 𝓑' 𝓦 ∘ₗ hmap 𝓦.toGrModule h +
    hmap 𝓦.toGrModule h ∘ₗ tmodD 𝓑 𝓦) (g := bmap 𝓦.toGrModule φ - bmap 𝓦.toGrModule ψ)
    (tmk_ext fun i j b hb x _ ↦ ?_) y
  have hi : (i + -1).negOnePow = -i.negOnePow := by
    rw [← sub_eq_add_neg, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [hmap_tmk, tmodD_tmk 𝓦 (hh _ _ hb), tmodD_tmk 𝓦 hb, map_add, map_units_smul, hmap_tmk,
    hmap_tmk, bmap_tmk, bmap_tmk, hi, ← LinearMap.sub_apply, ← map_sub, ← hd, map_add,
    LinearMap.add_apply, Units.neg_smul]
  abel

end Module

end HolFol
