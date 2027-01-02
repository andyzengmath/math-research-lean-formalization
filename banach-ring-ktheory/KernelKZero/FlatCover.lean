module

public import KernelJets.JetQuotient
public import KernelJets.Scalars

/-!
# Flat functions and flat families of kernels for a cover by two closed sets

Let `X` and `Z` be closed subsets of `ℝ ⧸ Γ` with `X ∪ Z = ℝ ⧸ Γ`, and let `Y = X ∩ Z`. For example,
`Z` is a closed arc of a circle, `X` is the complement of its interior, and `Y` consists of the two
endpoints. This file proves Lemma 3.4 of the paper *Negative algebraic K-theory of smooth kernel
algebras*, label `lem:stationary-closed-cover`, in this generality.

* Let `I_C` be the ideal of the smooth functions on `ℝ ⧸ Γ` which are flat on `C`, here
  `flatFunctionIdeal Γ C`. Then `I_X ∩ I_Z = 0` and `I_X + I_Z = I_Y` (`flatFunctionIdeal_inf`,
  `flatFunctionIdeal_sup`).
* The same is true for the ideals `𝓙_C` of the families of kernels which are flat on `C`, here
  `flatKernels Γ C` (`flatKernels_inf`, `flatKernels_sup`).
* So the sequences `0 → I_X → C_Z → C_Y → 0` and `0 → 𝓙_X → 𝓓_Z → 𝓓_Y → 0` are exact, where
  `C_Z = C^∞ / I_Z` and `𝓓_Z = 𝓓 / 𝓙_Z` (`exact_functionQuotient`, `exact_kernelQuotient`).

The theorems `closedCover_functions` and `closedCover_kernels` collect these statements for a closed
set `Z`, the complement `X` of its interior and its boundary `Y`, as in the paper.

The proof extends the restriction of a function to `Z` by zero. If a smooth function on a normed
space is flat on the frontier of a set `S`, then its product with the indicator function of `S` is
smooth, and the derivatives of this product are the products of the derivatives with the indicator
function (`contDiff_indicator_of_isFlatOn`, `iteratedFDeriv_indicator`).
-/

@[expose] public section

open HUnital KernelJets Set SmoothKernels
open scoped ContDiff

namespace KernelKZero

section Indicator

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {S : Set V} {g : V → G}

theorem hasFDerivAt_indicator (hg : Differentiable ℝ g) (h₀ : ∀ x ∈ frontier S, g x = 0)
    (h₁ : ∀ x ∈ frontier S, fderiv ℝ g x = 0) (x : V) :
    HasFDerivAt (S.indicator g) (S.indicator (fderiv ℝ g) x) x := by
  by_cases hx : x ∈ frontier S
  · have h₂ : S.indicator g x = 0 := indicator_apply_eq_zero.2 fun _ ↦ h₀ x hx
    have h₃ : HasFDerivAt g (0 : V →L[ℝ] G) x := h₁ x hx ▸ (hg x).hasFDerivAt
    rw [indicator_apply_eq_zero.2 fun _ ↦ h₁ x hx]
    rw [hasFDerivAt_iff_isLittleO] at h₃ ⊢
    refine (Asymptotics.isBigO_of_le _ fun y ↦ ?_).trans_isLittleO h₃
    rw [h₂, h₀ x hx]
    simpa only [zero_apply, sub_zero] using norm_indicator_le_norm_self g y
  · by_cases hxS : x ∈ interior S
    · rw [indicator_of_mem (interior_subset hxS)]
      refine (hg x).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hxS] with y hy using indicator_of_mem hy g
    · have hx' : x ∉ closure S := fun h ↦ hx ⟨h, hxS⟩
      rw [indicator_of_notMem fun h ↦ hx' (subset_closure h)]
      refine (hasFDerivAt_const (0 : G) x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy using
        indicator_of_notMem (fun h ↦ hy (subset_closure h)) g

theorem fderiv_iteratedFDeriv_eq_zero {A : Set V} (h : IsFlatOn g A) (j : ℕ) {x : V} (hx : x ∈ A) :
    fderiv ℝ (iteratedFDeriv ℝ j g) x = 0 := by
  have h₁ : ‖fderiv ℝ (iteratedFDeriv ℝ j g) x‖ = 0 := by
    rw [norm_fderiv_iteratedFDeriv, h (j + 1) x hx, norm_zero]
  refine ContinuousLinearMap.ext fun v ↦ norm_le_zero_iff.1 ?_
  exact (ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [h₁, zero_mul])

/-- If a smooth function is flat on the frontier of a set, then the derivatives of its restriction
to the set, extended by zero, are the restrictions of the derivatives, extended by zero. -/
theorem iteratedFDeriv_indicator (hg : ContDiff ℝ ∞ g) (h : IsFlatOn g (frontier S)) (j : ℕ) :
    iteratedFDeriv ℝ j (S.indicator g) = S.indicator (iteratedFDeriv ℝ j g) := by
  induction j with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact (indicator_comp_of_zero (map_zero _)).symm
  | succ j ih =>
    have h₁ : fderiv ℝ (S.indicator (iteratedFDeriv ℝ j g)) =
        S.indicator (fderiv ℝ (iteratedFDeriv ℝ j g)) :=
      funext fun x ↦ (hasFDerivAt_indicator
        (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)) (h j)
        (fun _ hx ↦ fderiv_iteratedFDeriv_eq_zero h j hx) x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, ih, iteratedFDeriv_succ_eq_comp_left, h₁]
    exact (indicator_comp_of_zero (LinearIsometryEquiv.map_zero _)).symm

/-- If a smooth function is flat on the frontier of a set, then its restriction to the set, extended
by zero, is smooth. -/
theorem contDiff_indicator_of_isFlatOn (hg : ContDiff ℝ ∞ g) (h : IsFlatOn g (frontier S)) :
    ContDiff ℝ ∞ (S.indicator g) := by
  refine contDiff_of_differentiable_iteratedFDeriv fun j _ x ↦ ?_
  rw [iteratedFDeriv_indicator hg h]
  exact (hasFDerivAt_indicator
    (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)) (h j)
    (fun _ hx ↦ fderiv_iteratedFDeriv_eq_zero h j hx) x).differentiableAt

/-- Let `X` and `Z` be closed sets which cover the space, and let `g` be a smooth function which is
flat on `X ∩ Z`. Then `g = g₁ + g₂` with smooth functions `g₁` and `g₂`, where `g₁` is flat on `X`
and `g₂` is flat on `Z`. Here `g₁` is the restriction of `g` to `Z`, extended by zero. -/
theorem indicator_of_isFlatOn_inter {X Z : Set V} (hX : IsClosed X) (hZ : IsClosed Z)
    (hXZ : X ∪ Z = univ) (hg : ContDiff ℝ ∞ g) (h : IsFlatOn g (X ∩ Z)) :
    ContDiff ℝ ∞ (Z.indicator g) ∧ IsFlatOn (Z.indicator g) X ∧
      IsFlatOn (fun x ↦ g x - Z.indicator g x) Z := by
  have h₀ : Zᶜ ⊆ X := fun x hx ↦ (hXZ.ge (mem_univ x)).resolve_right hx
  have h₁ : frontier Z ⊆ X ∩ Z := fun x hx ↦
    ⟨closure_minimal h₀ hX (frontier_eq_closure_inter_closure.le hx).2, hZ.frontier_subset hx⟩
  have h₂ := contDiff_indicator_of_isFlatOn hg (h.mono h₁)
  refine ⟨h₂, fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · rw [iteratedFDeriv_indicator hg (h.mono h₁), indicator_apply_eq_zero]
    exact fun hxZ ↦ h j x ⟨hx, hxZ⟩
  · have h₃ : (fun x ↦ g x - Z.indicator g x) = g - Z.indicator g := rfl
    rw [h₃, iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      (h₂.of_le (by exact_mod_cast le_top)).contDiffAt, iteratedFDeriv_indicator hg (h.mono h₁),
      indicator_of_mem hx, sub_self]

end Indicator

section Exact

/-- A set and the complement of its interior cover the space. -/
theorem compl_interior_union {X : Type*} [TopologicalSpace X] (Z : Set X) :
    (interior Z)ᶜ ∪ Z = univ :=
  eq_univ_of_forall fun x ↦ (em (x ∈ Z)).elim .inr fun h ↦ .inl fun h' ↦ h (interior_subset h')

/-- The intersection of a closed set and the complement of its interior is the boundary. -/
theorem compl_interior_inter {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsClosed Z) :
    (interior Z)ᶜ ∩ Z = frontier Z := by
  rw [hZ.frontier_eq, inter_comm, sdiff_eq]

/-- Let `I`, `J` and `K` be submodules with `I ∩ J = 0` and `I + J = K`. Then the sequence
`0 → I → M / J → M / K → 0` is exact. -/
theorem exact_of_inf_of_sup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {I J K : Submodule R M} (h₁ : I ⊓ J = ⊥) (h₂ : I ⊔ J = K) {f : M ⧸ J → M ⧸ K}
    (hf : ∀ x, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    Function.Injective (fun x : I ↦ (Submodule.Quotient.mk x.1 : M ⧸ J)) ∧
      Function.Exact (fun x : I ↦ (Submodule.Quotient.mk x.1 : M ⧸ J)) f ∧
      Function.Surjective f := by
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : x.1 - y.1 ∈ I ⊓ J := ⟨sub_mem x.2 y.2, (Submodule.Quotient.eq J).1 hxy⟩
    rw [h₁, Submodule.mem_bot, sub_eq_zero] at h
    exact Subtype.ext h
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hf, Submodule.Quotient.mk_eq_zero, ← h₂, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨⟨y, hy⟩, (Submodule.Quotient.eq J).2 (by simpa using neg_mem hz)⟩
    · rintro ⟨y, hy⟩
      exact ⟨y.1, y.2, x - y.1, (Submodule.Quotient.eq J).1 hy.symm, add_sub_cancel _ _⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, hf x⟩

end Exact

section Functions

variable {Γ : AddSubgroup ℝ} {X Z C C' : Set (ℝ ⧸ Γ)}

theorem isClosed_preimage_mk {B : Type*} [NormedAddCommGroup B] {Γ : AddSubgroup B}
    {C : Set (B ⧸ Γ)} (hC : IsClosed C) : IsClosed {b : B | (b : B ⧸ Γ) ∈ C} :=
  hC.preimage QuotientAddGroup.continuous_mk

theorem preimage_mk_union {B : Type*} [NormedAddCommGroup B] {Γ : AddSubgroup B}
    {X Z : Set (B ⧸ Γ)} (h : X ∪ Z = univ) :
    {b : B | (b : B ⧸ Γ) ∈ X} ∪ {b : B | (b : B ⧸ Γ) ∈ Z} = univ :=
  eq_univ_of_forall fun b ↦ h.ge (mem_univ (b : B ⧸ Γ))

variable (Γ) in
/-- The ideal `I_C` of the smooth functions on `ℝ ⧸ Γ` which are flat on `C`, that is, vanish on `C`
with all their derivatives. -/
def flatFunctionIdeal (C : Set (ℝ ⧸ Γ)) : Ideal (smoothFunctions Γ) where
  carrier := {f | f.1 ∈ flatFunctionsQuotient Γ C}
  add_mem' hf hg := (flatFunctionsQuotient Γ C).add_mem hf hg
  zero_mem' := (flatFunctionsQuotient Γ C).zero_mem
  smul_mem' g _ hf := mul_mem_flatFunctions g.2 hf

theorem mem_flatFunctionIdeal {f : smoothFunctions Γ} :
    f ∈ flatFunctionIdeal Γ C ↔ f.1 ∈ flatFunctionsQuotient Γ C := .rfl

theorem mem_flatFunctionIdeal_iff_isFlatOn {f : smoothFunctions Γ} : f ∈ flatFunctionIdeal Γ C ↔
    IsFlatOn (fun x : ℝ ↦ f.1 x) {x : ℝ | (x : ℝ ⧸ Γ) ∈ C} :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨f.2, h⟩⟩

theorem flatFunctionIdeal_anti (h : C' ⊆ C) : flatFunctionIdeal Γ C ≤ flatFunctionIdeal Γ C' :=
  fun _ hf ↦ ⟨hf.1, hf.2.mono fun _ hx ↦ h hx⟩

/-- **Lemma 3.4** for functions, first part: if `X` and `Z` cover `ℝ ⧸ Γ`, then `I_X ∩ I_Z = 0`. -/
theorem flatFunctionIdeal_inf (h : X ∪ Z = univ) :
    flatFunctionIdeal Γ X ⊓ flatFunctionIdeal Γ Z = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rcases h.ge (mem_univ (x : ℝ ⧸ Γ)) with hx | hx
  exacts [hf.1.2.eq_zero (x := x) hx, hf.2.2.eq_zero (x := x) hx]

/-- **Lemma 3.4** for functions, second part: if the closed sets `X` and `Z` cover `ℝ ⧸ Γ`, then
`I_X + I_Z = I_Y` for `Y = X ∩ Z`. -/
theorem flatFunctionIdeal_sup (hX : IsClosed X) (hZ : IsClosed Z) (h : X ∪ Z = univ) :
    flatFunctionIdeal Γ X ⊔ flatFunctionIdeal Γ Z = flatFunctionIdeal Γ (X ∩ Z) := by
  refine le_antisymm (sup_le (flatFunctionIdeal_anti inter_subset_left)
    (flatFunctionIdeal_anti inter_subset_right)) fun f hf ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := indicator_of_isFlatOn_inter (isClosed_preimage_mk hX)
    (isClosed_preimage_mk hZ) (preimage_mk_union h) f.2 hf.2
  have h₄ : {x : ℝ | (x : ℝ ⧸ Γ) ∈ Z}.indicator (fun x : ℝ ↦ f.1 x) =
      fun x : ℝ ↦ Z.indicator f.1 x := rfl
  rw [h₄] at h₁ h₂ h₃
  let f₁ : smoothFunctions Γ := ⟨Z.indicator f.1, h₁⟩
  exact Submodule.mem_sup.2 ⟨f₁, ⟨h₁, h₂⟩, f - f₁, ⟨(f - f₁).2, h₃⟩, add_sub_cancel _ _⟩

variable (Γ) in
/-- The algebra `C_C = C^∞(ℝ ⧸ Γ) / I_C`. Its elements are the smooth functions up to functions
which are flat on `C`. -/
def FunctionQuotient (C : Set (ℝ ⧸ Γ)) : Type := smoothFunctions Γ ⧸ flatFunctionIdeal Γ C

namespace FunctionQuotient

noncomputable instance : CommRing (FunctionQuotient Γ C) :=
  inferInstanceAs (CommRing (smoothFunctions Γ ⧸ flatFunctionIdeal Γ C))

noncomputable instance : Algebra ℂ (FunctionQuotient Γ C) :=
  inferInstanceAs (Algebra ℂ (smoothFunctions Γ ⧸ flatFunctionIdeal Γ C))

variable (C) in
/-- The class of a smooth function in `C_C`. -/
noncomputable def mk : smoothFunctions Γ →+* FunctionQuotient Γ C :=
  Ideal.Quotient.mk (flatFunctionIdeal Γ C)

theorem mk_smul (c : ℂ) (f : smoothFunctions Γ) : mk C (c • f) = c • mk C f := rfl

theorem mk_surjective : Function.Surjective (mk (Γ := Γ) C) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {f : smoothFunctions Γ} : mk C f = 0 ↔ f ∈ flatFunctionIdeal Γ C :=
  Ideal.Quotient.eq_zero_iff_mem

/-- A homomorphism which vanishes on `I_C` defines a homomorphism on `C_C`. -/
noncomputable def lift {A : Type*} [Ring A] (φ : smoothFunctions Γ →+* A)
    (h : ∀ f ∈ flatFunctionIdeal Γ C, φ f = 0) : FunctionQuotient Γ C →+* A :=
  Ideal.Quotient.lift (flatFunctionIdeal Γ C) φ h

theorem lift_mk {A : Type*} [Ring A] (φ : smoothFunctions Γ →+* A)
    (h : ∀ f ∈ flatFunctionIdeal Γ C, φ f = 0) (f : smoothFunctions Γ) :
    lift φ h (mk C f) = φ f := rfl

/-- Two homomorphisms on `C_C` are equal if they have the same values on the classes of functions.
-/
theorem hom_ext {A : Type*} [Ring A] {φ ψ : FunctionQuotient Γ C →+* A}
    (h : ∀ f, φ (mk C f) = ψ (mk C f)) : φ = ψ :=
  RingHom.ext fun x ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective x
    exact h f

/-- The restriction map `C_C → C_C'` for `C' ⊆ C`. -/
noncomputable def restrict (h : C' ⊆ C) : FunctionQuotient Γ C →+* FunctionQuotient Γ C' :=
  lift (mk C') fun _ hf ↦ mk_eq_zero.2 (flatFunctionIdeal_anti h hf)

theorem restrict_mk (h : C' ⊆ C) (f : smoothFunctions Γ) : restrict h (mk C f) = mk C' f := rfl

theorem restrict_smul (h : C' ⊆ C) (c : ℂ) (x : FunctionQuotient Γ C) :
    restrict h (c • x) = c • restrict h x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  rfl

end FunctionQuotient

/-- **Lemma 3.4** for functions, third part: if the closed sets `X` and `Z` cover `ℝ ⧸ Γ` and
`Y = X ∩ Z`, then the sequence `0 → I_X → C_Z → C_Y → 0` is exact. -/
theorem exact_functionQuotient {Y : Set (ℝ ⧸ Γ)} (hX : IsClosed X) (hZ : IsClosed Z)
    (h : X ∪ Z = univ) (hY : X ∩ Z = Y) (hYZ : Y ⊆ Z) :
    Function.Injective (fun f : flatFunctionIdeal Γ X ↦ FunctionQuotient.mk Z f.1) ∧
      Function.Exact (fun f : flatFunctionIdeal Γ X ↦ FunctionQuotient.mk Z f.1)
        (FunctionQuotient.restrict hYZ) ∧
      Function.Surjective (FunctionQuotient.restrict hYZ) := by
  subst hY
  exact exact_of_inf_of_sup (flatFunctionIdeal_inf h) (flatFunctionIdeal_sup hX hZ h) fun _ ↦ rfl

/-- **Lemma 3.4** for functions. Let `Z` be a closed subset of `ℝ ⧸ Γ`, for example a closed arc of
a circle. Let `X` be the complement of the interior of `Z`, and let `Y` be the boundary of `Z`. Then
`I_X ∩ I_Z = 0` and `I_X + I_Z = I_Y`, and the sequence `0 → I_X → C_Z → C_Y → 0` is exact. The map
`I_X → C_Z` is the restriction of the homomorphism `FunctionQuotient.mk Z` to the ideal `I_X`. The
maps `I_X → C_Z` and `C_Z → C_Y` preserve products, and they are linear over `ℂ`
(`FunctionQuotient.mk_smul`, `FunctionQuotient.restrict_smul`). -/
theorem closedCover_functions (hZ : IsClosed Z) :
    flatFunctionIdeal Γ (interior Z)ᶜ ⊓ flatFunctionIdeal Γ Z = ⊥ ∧
      flatFunctionIdeal Γ (interior Z)ᶜ ⊔ flatFunctionIdeal Γ Z =
        flatFunctionIdeal Γ (frontier Z) ∧
      Function.Injective (fun f : flatFunctionIdeal Γ (interior Z)ᶜ ↦
        FunctionQuotient.mk Z f.1) ∧
      Function.Exact (fun f : flatFunctionIdeal Γ (interior Z)ᶜ ↦ FunctionQuotient.mk Z f.1)
        (FunctionQuotient.restrict hZ.frontier_subset) ∧
      Function.Surjective (FunctionQuotient.restrict (Γ := Γ) hZ.frontier_subset) :=
  ⟨flatFunctionIdeal_inf (compl_interior_union Z), compl_interior_inter hZ ▸
    flatFunctionIdeal_sup isOpen_interior.isClosed_compl hZ (compl_interior_union Z),
    exact_functionQuotient isOpen_interior.isClosed_compl hZ (compl_interior_union Z)
      (compl_interior_inter hZ) hZ.frontier_subset⟩

end Functions

section Kernels

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {Γ : AddSubgroup B} {X Z C C' : Set (B ⧸ Γ)}

theorem flatKernels_anti (h : C' ⊆ C) :
    (flatKernels Γ C).toSubmodule ≤ (flatKernels Γ C').toSubmodule :=
  fun _ hK ↦ IsFlatOn.mono hK fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- **Lemma 3.4** for families of kernels, first part: if `X` and `Z` cover the base, then
`𝓙_X ∩ 𝓙_Z = 0`. -/
theorem flatKernels_inf (h : X ∪ Z = univ) :
    (flatKernels Γ X).toSubmodule ⊓ (flatKernels Γ Z).toSubmodule = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun K hK ↦ Subtype.ext (funext fun ⟨x, z⟩ ↦ ?_)
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  rcases h.ge (mem_univ (b : B ⧸ Γ)) with hb | hb
  exacts [(mem_flatKernels.1 hK.1).eq_zero (x := (b, z)) ⟨hb, mem_univ z⟩,
    (mem_flatKernels.1 hK.2).eq_zero (x := (b, z)) ⟨hb, mem_univ z⟩]

/-- **Lemma 3.4** for families of kernels, second part: if the closed sets `X` and `Z` cover the
base, then `𝓙_X + 𝓙_Z = 𝓙_Y` for `Y = X ∩ Z`. -/
theorem flatKernels_sup (hX : IsClosed X) (hZ : IsClosed Z) (h : X ∪ Z = univ) :
    (flatKernels Γ X).toSubmodule ⊔ (flatKernels Γ Z).toSubmodule =
      (flatKernels Γ (X ∩ Z)).toSubmodule := by
  refine le_antisymm (sup_le (flatKernels_anti inter_subset_left)
    (flatKernels_anti inter_subset_right)) fun K hK ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := indicator_of_isFlatOn_inter
    ((isClosed_preimage_mk hX).prod (isClosed_univ (X := ℝ × ℝ)))
    ((isClosed_preimage_mk hZ).prod isClosed_univ)
    (by rw [← union_prod, preimage_mk_union h, univ_prod_univ]) K.2.1
    ((mem_flatKernels.1 hK).mono fun p hp ↦ ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2⟩)
  have h₄ : ({b : B | (b : B ⧸ Γ) ∈ Z} ×ˢ (univ : Set (ℝ × ℝ))).indicator
      (fun p : B × ℝ × ℝ ↦ K.1 (p.1, p.2)) =
      fun p : B × ℝ × ℝ ↦ (Z ×ˢ (univ : Set (ℝ × ℝ))).indicator K.1 (p.1, p.2) := rfl
  rw [h₄] at h₁ h₂ h₃
  obtain ⟨R, hR⟩ := K.2.2
  let K₁ : kernelFamilies Γ := ⟨(Z ×ˢ (univ : Set (ℝ × ℝ))).indicator K.1, h₁, R, fun x u v huv ↦
    indicator_apply_eq_zero.2 fun _ ↦ hR x u v huv⟩
  exact Submodule.mem_sup.2 ⟨K₁, h₂, K - K₁, h₃, add_sub_cancel _ _⟩

variable (Γ) in
/-- The algebra `𝓓_C = 𝓓 / 𝓙_C` of the families of kernels up to families which are flat on `C`. -/
abbrev KernelQuotient (C : Set (B ⧸ Γ)) : Type _ :=
  kernelFamilies Γ ⧸ (flatKernels Γ C).toSubmodule

/-- The quotient map of an algebra by a two-sided ideal, as a homomorphism of algebras. -/
def quotientMk {D : Type*} [NonUnitalRing D] [Module ℂ D] (J : Submodule ℂ D) [IsTwoSidedIdeal J] :
    D →ₙₐ[ℂ] D ⧸ J :=
  { J.mkQ with
    map_zero' := map_zero J.mkQ
    map_mul' := fun _ _ ↦ rfl }

theorem quotientMk_apply {D : Type*} [NonUnitalRing D] [Module ℂ D] (J : Submodule ℂ D)
    [IsTwoSidedIdeal J] (x : D) : quotientMk J x = Submodule.Quotient.mk x := rfl

/-- The restriction map `𝓓_C → 𝓓_C'` for `C' ⊆ C`. -/
noncomputable def KernelQuotient.restrict (h : C' ⊆ C) :
    KernelQuotient Γ C →ₙₐ[ℂ] KernelQuotient Γ C' :=
  quotientLift _ (quotientMk _) fun _ hK ↦
    (Submodule.Quotient.mk_eq_zero _).2 (flatKernels_anti h hK)

theorem KernelQuotient.restrict_mk (h : C' ⊆ C) (K : kernelFamilies Γ) :
    restrict h (Submodule.Quotient.mk K) = Submodule.Quotient.mk K := rfl

/-- The homomorphism `𝓙_X → 𝓓_Z` which sends a family to its class. -/
noncomputable def flatKernelsToQuotient (X Z : Set (B ⧸ Γ)) :
    flatKernels Γ X →ₙₐ[ℂ] KernelQuotient Γ Z :=
  (quotientMk (flatKernels Γ Z).toSubmodule).comp
    (NonUnitalSubalgebraClass.subtype (flatKernels Γ X))

theorem flatKernelsToQuotient_apply (X Z : Set (B ⧸ Γ)) (K : flatKernels Γ X) :
    flatKernelsToQuotient X Z K = Submodule.Quotient.mk K.1 := rfl

/-- **Lemma 3.4** for families of kernels, third part: if the closed sets `X` and `Z` cover the base
and `Y = X ∩ Z`, then the sequence `0 → 𝓙_X → 𝓓_Z → 𝓓_Y → 0` is exact. -/
theorem exact_kernelQuotient {Y : Set (B ⧸ Γ)} (hX : IsClosed X) (hZ : IsClosed Z)
    (h : X ∪ Z = univ) (hY : X ∩ Z = Y) (hYZ : Y ⊆ Z) :
    Function.Injective (flatKernelsToQuotient X Z) ∧
      Function.Exact (flatKernelsToQuotient X Z) (KernelQuotient.restrict hYZ) ∧
      Function.Surjective (KernelQuotient.restrict hYZ) := by
  subst hY
  exact exact_of_inf_of_sup (flatKernels_inf h) (flatKernels_sup hX hZ h) fun _ ↦ rfl

/-- **Lemma 3.4** for families of kernels. Let `Z` be a closed subset of the base, for example a
closed arc of a circle. Let `X` be the complement of the interior of `Z`, and let `Y` be the
boundary of `Z`. Then `𝓙_X ∩ 𝓙_Z = 0` and `𝓙_X + 𝓙_Z = 𝓙_Y`, and the sequence
`0 → 𝓙_X → 𝓓_Z → 𝓓_Y → 0` is exact. Its maps are homomorphisms of complex algebras. -/
theorem closedCover_kernels (hZ : IsClosed Z) :
    (flatKernels Γ (interior Z)ᶜ).toSubmodule ⊓ (flatKernels Γ Z).toSubmodule = ⊥ ∧
      (flatKernels Γ (interior Z)ᶜ).toSubmodule ⊔ (flatKernels Γ Z).toSubmodule =
        (flatKernels Γ (frontier Z)).toSubmodule ∧
      Function.Injective (flatKernelsToQuotient (interior Z)ᶜ Z) ∧
      Function.Exact (flatKernelsToQuotient (interior Z)ᶜ Z)
        (KernelQuotient.restrict hZ.frontier_subset) ∧
      Function.Surjective (KernelQuotient.restrict (Γ := Γ) hZ.frontier_subset) :=
  ⟨flatKernels_inf (compl_interior_union Z), compl_interior_inter hZ ▸
    flatKernels_sup isOpen_interior.isClosed_compl hZ (compl_interior_union Z),
    exact_kernelQuotient isOpen_interior.isClosed_compl hZ (compl_interior_union Z)
      (compl_interior_inter hZ) hZ.frontier_subset⟩

end Kernels

end KernelKZero
