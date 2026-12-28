module

public import HolFol.Extension
import HolFol.Concentrated

/-!
# Extension of brackets along an action

Let `𝓦` be a graded module and let `𝓐'` be a graded-commutative dg algebra. Suppose that the words
of `𝓐' ⊗ 𝓦` act on `𝓐'` by an anchor `Q`, that is, by a derivation with values in the multilinear
maps. Then a family of brackets on `𝓦`, multilinear over `k`, has an extension to `𝓐' ⊗ 𝓦` which
satisfies the Leibniz rule with the anchor `Q`. The tensor product is over `k`.

If the elements of `𝓦` act on `𝓐'` by zero, then these are the brackets of the scalar extension in
`HolFol.Extension`. The Jacobi identities are not treated here. The result is used for the base
change of `L∞`-algebroids in `HolFol.BaseChange`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A A' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
variable {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]

/-- The graded module `𝓐' ⊗ 𝓦` over `𝓐'`, where the tensor product is over `k`. The action of `𝓐` on
`𝓦` is not used. -/
noncomputable def freeModule (𝓐' : Cdga k A') (𝓦 : GrModule 𝓐 W) : GrModule 𝓐' (A' ⊗[k] W) where
  gr m := Submodule.span k {z | ∃ i j, i + j = m ∧ ∃ a ∈ 𝓐'.gr i, ∃ x ∈ 𝓦.gr j, z = a ⊗ₜ x}
  decomposition := tensorDecomposition (𝒳 := 𝓐'.gr) (𝒴 := 𝓦.gr) (LinearEquiv.refl k (A' ⊗[k] W)) _
    fun _ ↦ rfl
  smul_mem {i j a z} ha hz := by
    induction hz using Submodule.span_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul r z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ r hz
    | mem z hz =>
      obtain ⟨s, t, hst, b, hb, x, hx, rfl⟩ := hz
      rw [TensorProduct.smul_tmul']
      exact Submodule.subset_span ⟨i + s, t, by omega, a * b, SetLike.mul_mem_graded ha hb, x, hx,
        rfl⟩

variable {𝓐' : Cdga k A'} {𝓦 : GrModule 𝓐 W}

theorem tmul_mem_freeModule {i j : ℤ} {a : A'} (ha : a ∈ 𝓐'.gr i) {x : W} (hx : x ∈ 𝓦.gr j) :
    a ⊗ₜ x ∈ (freeModule 𝓐' 𝓦).gr (i + j) :=
  Submodule.subset_span ⟨i, j, rfl, a, ha, x, hx, rfl⟩

theorem one_tmul_mem_freeModule (i : ℤ) (x : W) (hx : x ∈ 𝓦.gr i) :
    TensorProduct.mk k A' W 1 x ∈ (freeModule 𝓐' 𝓦).gr i := by
  have h := tmul_mem_freeModule (𝓐' := 𝓐') SetLike.GradedOne.one_mem hx
  rwa [zero_add] at h

section Aux

/-- To show that a linear map sends elements of degree `m` of `𝓐' ⊗ 𝓦` to a submodule, it is enough
to consider products of homogeneous elements. -/
theorem map_mem_of_mem_freeModule {X : Type*} [AddCommGroup X] [Module k X] {m : ℤ}
    (f : A' ⊗[k] W →ₗ[k] X) (S : Submodule k X)
    (h : ∀ i j, i + j = m → ∀ b ∈ 𝓐'.gr i, ∀ x ∈ 𝓦.gr j, f (b ⊗ₜ x) ∈ S) {y : A' ⊗[k] W}
    (hy : y ∈ (freeModule 𝓐' 𝓦).gr m) : f y ∈ S := by
  have h' : (freeModule 𝓐' 𝓦).gr m ≤ S.comap f := Submodule.span_le.2 (by
    rintro _ ⟨i, j, hij, b, hb, x, hx, rfl⟩
    exact h i j hij b hb x hx)
  exact h' hy

/-- Two linear maps agree on the elements of degree `m` of `𝓐' ⊗ 𝓦` if they agree on products of
homogeneous elements. -/
theorem eq_of_mem_freeModule {X : Type*} [AddCommGroup X] [Module k X] {m : ℤ}
    (f g : A' ⊗[k] W →ₗ[k] X)
    (h : ∀ i j, i + j = m → ∀ b ∈ 𝓐'.gr i, ∀ x ∈ 𝓦.gr j, f (b ⊗ₜ x) = g (b ⊗ₜ x)) {y : A' ⊗[k] W}
    (hy : y ∈ (freeModule 𝓐' 𝓦).gr m) : f y = g y := by
  have := map_mem_of_mem_freeModule (f - g) ⊥ (fun i j hij b hb x hx ↦ by
    simp [h i j hij b hb x hx]) hy
  simpa [sub_eq_zero] using this

/-! ### The part which is multilinear over `𝓐'` -/

/-- A map on the words of `𝓦`, multilinear over `k`, extends to a map on the words of `𝓐' ⊗ 𝓦`
which is multilinear over `𝓐'`. The proof applies the results of `HolFol.Extension` to `𝓦` as a
graded module over `k`. -/
theorem exists_isLin_extension {q₀ : GSym 𝓦.gr →ₗ[k] W}
    (hq₀ : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q₀) :
    ∃ q : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A' ⊗[k] W,
      IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) (freeModule 𝓐' 𝓦).gr 1 q ∧
      (∀ c, q (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = 1 ⊗ₜ q₀ c) ∧
      IsLin (freeModule 𝓐' 𝓦) 1 q := by
  let 𝓦₀ : GrModule (Cdga.ofComm k k) W :=
    { gr := 𝓦.gr
      decomposition := 𝓦.decomposition
      smul_mem := fun {i j a x} ha hx ↦ by
        rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
        · rw [zero_add]; exact Submodule.smul_mem _ a hx
        · rw [zero_smul]; exact zero_mem _ }
  let ρ : A' →ₗ[k] Module.End k (A' ⊗[k] W) := (Algebra.lsmul k k (A' ⊗[k] W)).toLinearMap
  have hρ : ∀ b y, ρ b y = b • y := fun _ _ ↦ rfl
  let q : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A' ⊗[k] W :=
    ParamExt.parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) ρ 1 (TensorProduct.mk k A' W 1 ∘ₗ q₀)
  have hq : ∀ {i b}, b ∈ 𝓐'.gr i → ∀ x c, q (ι (freeModule 𝓐' 𝓦).gr (b ⊗ₜ x) * c) =
      (1 * i).negOnePow • b • q (ι (freeModule 𝓐' 𝓦).gr (1 ⊗ₜ x) * c) := fun hb x c ↦
    ParamExt.parLin_parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ)
      (fun b b' ↦ LinearMap.ext fun y ↦ mul_smul b b' y) 1
      (TensorProduct.mk k A' W 1 ∘ₗ q₀) hb x c
  refine ⟨q, ?_, ?_, ?_⟩
  · refine ParamExt.isHomog_parExt (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ) (𝒩 := (freeModule 𝓐' 𝓦).gr)
      (fun hb hx ↦ (freeModule 𝓐' 𝓦).smul_mem hb hx) fun i c hc ↦ ?_
    exact one_tmul_mem_freeModule _ _ (hq₀ i c hc)
  · exact fun c ↦ ParamExt.parExt_incS (𝓑 := 𝓐') (𝓦 := 𝓦₀) (ρ := ρ)
      (LinearMap.ext fun y ↦ one_smul A' y) 1
      (TensorProduct.mk k A' W 1 ∘ₗ q₀) c
  · intro i a ha y c
    refine LinearMap.congr_fun (f := q ∘ₗ (mulι (𝒲 := (freeModule 𝓐' 𝓦).gr)).flip c ∘ₗ ρ a)
      (g := (1 * i).negOnePow • (ρ a ∘ₗ q ∘ₗ (mulι (𝒲 := (freeModule 𝓐' 𝓦).gr)).flip c))
      (tmul_ext_of_mem (𝒳 := 𝓐'.gr) (𝒴 := 𝓦.gr) fun s t b hb x hx ↦ ?_) y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, mulι_apply, hρ]
    rw [TensorProduct.smul_tmul', smul_eq_mul, hq (SetLike.mul_mem_graded ha hb), hq hb,
      ParamExt.act_units_smul, negOnePow_smul_smul, mul_smul, mul_add]

/-! ### The part which contains the anchor -/

section Anchor

variable (Q : A' →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A')

variable (𝓐' 𝓦) in
/-- The map `x ↦ (c ↦ ± c ⊗ x)`, which moves the letter `x` of `𝓦` to the right of the word `c`. -/
noncomputable def freeMoveRight : W →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k]
    GSym (freeModule 𝓐' 𝓦).gr ⊗[k] W :=
  (DirectSum.toModule k ℤ _ fun j ↦
    (TensorProduct.mk k (GSym (freeModule 𝓐' 𝓦).gr) W ∘ₗ
      sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j).flip ∘ₗ (𝓦.gr j).subtype) ∘ₗ
        (decomposeLinearEquiv 𝓦.gr).toLinearMap

theorem freeMoveRight_apply {j : ℤ} {x : W} (hx : x ∈ 𝓦.gr j) (c : GSym (freeModule 𝓐' 𝓦).gr) :
    freeMoveRight 𝓐' 𝓦 x c = sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c ⊗ₜ x := by
  simp only [freeMoveRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝓦.gr hx, ← lof_eq_of k, toModule_lof]
  rfl

/-- The covariant derivative `b ⊗ x ↦ (c ↦ ± Q b c ⊗ x)` on `𝓐' ⊗ 𝓦`, which differentiates the
coefficients along the anchor `Q`. -/
noncomputable def freeConn : A' ⊗[k] W →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A' ⊗[k] W :=
  TensorProduct.lift ((LinearMap.llcomp k (GSym (freeModule 𝓐' 𝓦).gr)
    (GSym (freeModule 𝓐' 𝓦).gr ⊗[k] W) (A' ⊗[k] W) ∘ₗ LinearMap.rTensorHom W ∘ₗ Q).compl₂
      (freeMoveRight 𝓐' 𝓦))

theorem freeConn_tmul (b : A') {j : ℤ} {x : W} (hx : x ∈ 𝓦.gr j)
    (c : GSym (freeModule 𝓐' 𝓦).gr) :
    freeConn Q (b ⊗ₜ x) c = Q b (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c) ⊗ₜ x := by
  change LinearMap.rTensor W (Q b) (freeMoveRight 𝓐' 𝓦 x c) = _
  rw [freeMoveRight_apply hx, LinearMap.rTensor_tmul]

variable {Q}

/-- The covariant derivative vanishes on the letters of `𝓦`. -/
theorem freeConn_one_tmul (hQ : ∀ c, Q 1 c = 0) (x : W) : freeConn Q (1 ⊗ₜ x) = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  have h : (freeConn Q).flip c ∘ₗ TensorProduct.mk k A' W 1 = 0 :=
    hom_ext_of_mem (𝒲 := 𝓦.gr) fun j x hx ↦ by
      change freeConn Q (1 ⊗ₜ x) c = 0
      rw [freeConn_tmul Q 1 hx, hQ, TensorProduct.zero_tmul]
  exact LinearMap.congr_fun h x

theorem isHomog_freeConn
    (hQ : ∀ {i a}, a ∈ 𝓐'.gr i →
      IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) 𝓐'.gr (i + 1) (Q a))
    {j : ℤ} {y : A' ⊗[k] W} (hy : y ∈ (freeModule 𝓐' 𝓦).gr j) :
    IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) (freeModule 𝓐' 𝓦).gr (1 + j) (freeConn Q y) := by
  intro l c hc
  refine map_mem_of_mem_freeModule ((freeConn Q).flip c) _ (fun s t hst b hb x hx ↦ ?_) hy
  rw [LinearMap.flip_apply, freeConn_tmul Q b hx]
  have h := tmul_mem_freeModule (hQ hb _ _ (sg_mem hc t)) hx
  rwa [show l + (s + 1) + t = l + (1 + j) by omega] at h

theorem isLin_freeConn
    (hQ : ∀ {j b}, b ∈ 𝓐'.gr j → IsLin (freeModule 𝓐' 𝓦) (j + 1) (Q b))
    {j : ℤ} {y : A' ⊗[k] W} (hy : y ∈ (freeModule 𝓐' 𝓦).gr j) :
    IsLin (freeModule 𝓐' 𝓦) (1 + j) (freeConn Q y) := by
  intro i a ha z c
  refine eq_of_mem_freeModule ((freeConn Q).flip (ι (freeModule 𝓐' 𝓦).gr (a • z) * c))
    (((1 + j) * i).negOnePow • (Algebra.lsmul k k (A' ⊗[k] W) a ∘ₗ
      (freeConn Q).flip (ι (freeModule 𝓐' 𝓦).gr z * c))) (fun s t hst b hb x hx ↦ ?_) hy
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    freeConn_tmul Q b hx, freeConn_tmul Q b hx, sg_ι_mul_of_letter, sg_ι_mul_of_letter,
    sg_smul_module ha, map_units_smul, smul_mul_assoc, map_units_smul, hQ hb ha,
    negOnePow_smul_smul, ParamExt.units_smul_tmul, Algebra.lsmul_apply, TensorProduct.smul_tmul']
  congr 1
  subst hst
  sign

/-- The covariant derivative satisfies the Leibniz rule. -/
theorem freeConn_smul
    (hQ : ∀ {i a}, a ∈ 𝓐'.gr i →
      IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) 𝓐'.gr (i + 1) (Q a))
    (hQ' : ∀ {i j a b}, a ∈ 𝓐'.gr i → b ∈ 𝓐'.gr j → ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    {i j : ℤ} {a : A'} {y : A' ⊗[k] W} (ha : a ∈ 𝓐'.gr i) (hy : y ∈ (freeModule 𝓐' 𝓦).gr j)
    (c : GSym (freeModule 𝓐' 𝓦).gr) :
    freeConn Q (a • y) c = i.negOnePow • a • freeConn Q y c +
      Q a (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c) • y := by
  induction c using Decomposition.inductionOn (GSym.gr (freeModule 𝓐' 𝓦).gr) with
  | zero => simp
  | add c c' h h' => simp only [map_add, smul_add, add_smul, h, h']; abel
  | @homogeneous l c =>
    let L : A' →ₗ[k] A' ⊗[k] W →ₗ[k] A' ⊗[k] W := (Algebra.lsmul k k (A' ⊗[k] W)).toLinearMap
    refine eq_of_mem_freeModule ((freeConn Q).flip c ∘ₗ L a)
      (i.negOnePow • (L a ∘ₗ (freeConn Q).flip c) +
        L (Q a (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c))) (fun s t hst b hb x hx ↦ ?_) hy
    change freeConn Q (a • b ⊗ₜ x) c = i.negOnePow • a • freeConn Q (b ⊗ₜ x) c +
      Q a (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c) • b ⊗ₜ x
    have hc := 𝓐'.comm hb (hQ ha _ _ c.2)
    rw [TensorProduct.smul_tmul', smul_eq_mul, freeConn_tmul Q _ hx, freeConn_tmul Q _ hx,
      hQ' ha hb, sg_apply c.2, sg_apply c.2, map_units_smul, map_units_smul, map_units_smul,
      mul_smul_comm, hc, TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, add_comm]
    simp only [ParamExt.units_smul_tmul, negOnePow_smul_smul, smul_mul_assoc, mul_smul_comm]
    congr 2
    subst hst
    sign

end Anchor

/-- The symmetrized covariant derivative vanishes on the words of `𝓦`. -/
theorem symm_freeConn_map {Q : A' →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A'}
    (hQ : ∀ c, Q 1 c = 0) (c : GSym 𝓦.gr) :
    symm (freeConn Q) (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = 0 := by
  rw [symm_eq_lift_comul, comul_map]
  refine LinearMap.congr_fun (f := TensorProduct.lift (freeConn Q ∘ₗ
    letter (freeModule 𝓐' 𝓦).gr) ∘ₗ TensorProduct.map _ _) (g := 0)
    (TensorProduct.ext' fun u v ↦ ?_) (comul c)
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, letter_map, TensorProduct.mk_apply, freeConn_one_tmul hQ]
  rfl

end Aux

/-- **Extension of brackets along an action.** Let `q₀` be a family of brackets on `𝓦`, multilinear
over `k`, and let `Q` be an anchor for the words of `𝓐' ⊗ 𝓦`. Then there are brackets `q` on
`𝓐' ⊗ 𝓦` which extend `q₀` and satisfy the Leibniz rule with the anchor `Q`. -/
theorem exists_action_bracket {q₀ : GSym 𝓦.gr →ₗ[k] W} (hq₀ : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q₀)
    (hq₀1 : q₀ 1 = 0) {Q : A' →ₗ[k] GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A'}
    (isHomog_Q : ∀ {i a}, a ∈ 𝓐'.gr i →
      IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) 𝓐'.gr (i + 1) (Q a))
    (Q_mul : ∀ {i j a b}, a ∈ 𝓐'.gr i → b ∈ 𝓐'.gr j → ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (isLin_Q : ∀ {j b}, b ∈ 𝓐'.gr j → IsLin (freeModule 𝓐' 𝓦) (j + 1) (Q b)) :
    ∃ q : GSym (freeModule 𝓐' 𝓦).gr →ₗ[k] A' ⊗[k] W,
      IsHomog (GSym.gr (freeModule 𝓐' 𝓦).gr) (freeModule 𝓐' 𝓦).gr 1 q ∧ q 1 = 0 ∧
      (∀ c, q (GSym.map (TensorProduct.mk k A' W 1) one_tmul_mem_freeModule c) = 1 ⊗ₜ q₀ c) ∧
      ∀ {i j a x}, a ∈ 𝓐'.gr i → x ∈ (freeModule 𝓐' 𝓦).gr j → ∀ c,
        q (ι (freeModule 𝓐' 𝓦).gr (a • x) * c) =
          i.negOnePow • a • q (ι (freeModule 𝓐' 𝓦).gr x * c) +
            Q a (sg (GSym.gr (freeModule 𝓐' 𝓦).gr) j c) • x := by
  obtain ⟨q', hq'1, hq'2, hq'3⟩ := exists_isLin_extension (𝓐' := 𝓐') hq₀
  have hQ1 : ∀ c, Q 1 c = 0 := fun c ↦ by
    have h := Q_mul (SetLike.GradedOne.one_mem (A := 𝓐'.gr)) SetLike.GradedOne.one_mem c
    rw [zero_mul, Int.negOnePow_zero, one_smul, mul_one, one_mul] at h
    exact left_eq_add.1 h
  refine ⟨q' + symm (freeConn Q),
    hq'1.add (isHomog_symm fun i x hx ↦ isHomog_freeConn isHomog_Q hx), ?_, fun c ↦ ?_,
    fun {i j a x} ha hx c ↦ ?_⟩
  · have h := hq'2 1
    rw [map_one, hq₀1, TensorProduct.tmul_zero] at h
    rw [LinearMap.add_apply, h, symm_one, add_zero]
  · rw [LinearMap.add_apply, hq'2, symm_freeConn_map hQ1, add_zero]
  · rw [LinearMap.add_apply, LinearMap.add_apply, hq'3 ha,
      symm_leibniz (freeConn_smul isHomog_Q Q_mul) (isLin_freeConn isLin_Q) ha hx, one_mul,
      smul_add, smul_add, add_assoc]

end HolFol
