module

public import EndpointMatrices.FlatIdeal
public import HUnital.FlatIdeals

/-!
# The endpoint-flat ideal of an interval is H-unital

Let `a < b`, and let `C^∞_ext([a, b]; ℂ)` be the algebra of the restrictions to `[a, b]` of smooth
functions on the line. The functions `f` in this algebra with `f⁽ʲ⁾(a) = f⁽ʲ⁾(b) = 0` for all
`j ≥ 0` form an ideal, here `intervalFlatIdeal`. It is H-unital (`isHUnital_intervalFlatIdeal`). The
same holds for every family of intervals `[a i, b i]` with `a i < b i`, that is, for the ideal
`EndpointMatrices.flatIdeal` (`isHUnital_flatIdeal`).

The extension by zero of an element of the ideal is a smooth function on the line which is flat
outside the open interval (`exists_mem_flatFunctions`). So the division of flat functions applies.

This is the second part of Lemma A.2 of the paper *Negative algebraic K-theory of smooth kernel
algebras*, label `lem:scalar-flat-ideal-hunital`. The first part is in `HUnital.FlatIdeals`.
-/

@[expose] public section

open EndpointMatrices Filter PowerSeries Set Topology
open scoped ContDiff Nat

namespace HUnital

section Indicator

variable {S : Set ℝ} {g : ℝ → ℂ}

theorem hasDerivAt_indicator (hg : Differentiable ℝ g) (h₀ : ∀ x ∈ frontier S, g x = 0)
    (h₁ : ∀ x ∈ frontier S, deriv g x = 0) (x : ℝ) :
    HasDerivAt (S.indicator g) (S.indicator (deriv g) x) x := by
  by_cases hx : x ∈ frontier S
  · have h₂ : S.indicator g x = 0 := indicator_apply_eq_zero.2 fun _ ↦ h₀ x hx
    have h₃ : HasDerivAt g 0 x := h₁ x hx ▸ (hg x).hasDerivAt
    rw [indicator_apply_eq_zero.2 fun _ ↦ h₁ x hx]
    rw [hasDerivAt_iff_isLittleO] at h₃ ⊢
    refine (Asymptotics.isBigO_of_le _ fun y ↦ ?_).trans_isLittleO h₃
    rw [h₂, h₀ x hx]
    simpa only [smul_zero, sub_zero] using norm_indicator_le_norm_self g y
  · by_cases hxS : x ∈ interior S
    · rw [indicator_of_mem (interior_subset hxS)]
      refine (hg x).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hxS] with y hy using indicator_of_mem hy g
    · have hx' : x ∉ closure S := fun h ↦ hx ⟨h, hxS⟩
      rw [indicator_of_notMem fun h ↦ hx' (subset_closure h)]
      refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy using
        indicator_of_notMem (fun h ↦ hy (subset_closure h)) g

theorem iteratedDeriv_indicator (hg : ContDiff ℝ ∞ g)
    (h : ∀ (j : ℕ), ∀ x ∈ frontier S, iteratedDeriv j g x = 0) (j : ℕ) :
    iteratedDeriv j (S.indicator g) = S.indicator (iteratedDeriv j g) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    refine funext fun x ↦ (hasDerivAt_indicator (hg.differentiable_iteratedDeriv j
      (by exact_mod_cast ENat.natCast_lt_top j)) (h j) (fun x hx ↦ ?_) x).deriv
    rw [← iteratedDeriv_succ]
    exact h (j + 1) x hx

/-- If a smooth function is flat on the frontier of a set, then its restriction to the set, extended
by zero, is smooth. -/
theorem contDiff_indicator (hg : ContDiff ℝ ∞ g)
    (h : ∀ (j : ℕ), ∀ x ∈ frontier S, iteratedDeriv j g x = 0) : ContDiff ℝ ∞ (S.indicator g) := by
  refine contDiff_of_differentiable_iteratedDeriv fun j _ x ↦ ?_
  rw [iteratedDeriv_indicator hg h]
  refine (hasDerivAt_indicator (hg.differentiable_iteratedDeriv j
    (by exact_mod_cast ENat.natCast_lt_top j)) (h j) (fun x hx ↦ ?_) x).differentiableAt
  rw [← iteratedDeriv_succ]
  exact h (j + 1) x hx

end Indicator

section Interval

variable {a b : ℝ}

/-- The ideal of the functions in `C^∞_ext([a, b]; ℂ)` which vanish at both endpoints with all their
derivatives. For `[0, 1]` this is the ideal `I_fl`. -/
def intervalFlatIdeal (h : a < b) : NonUnitalSubalgebra ℂ (smoothExt a b) where
  carrier := {f | taylorPair h f = 0}
  add_mem' hf hg := (map_add _ _ _).trans (by rw [hf, hg, add_zero])
  zero_mem' := map_zero _
  mul_mem' hf hg := (map_mul _ _ _).trans (by rw [hf, hg, mul_zero])
  smul_mem' c f hf := by
    rw [mem_ofPred_eq, Algebra.smul_def, map_mul, hf, mul_zero]

/-- The derivatives at the endpoints can be computed with any smooth extension `g` of `f`. -/
theorem mem_intervalFlatIdeal_iff (h : a < b) {f : smoothExt a b} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ x : Icc a b, g x = f.1 x) :
    f ∈ intervalFlatIdeal h ↔ ∀ j : ℕ, iteratedDeriv j g a = 0 ∧ iteratedDeriv j g b = 0 := by
  have hj (x : Icc a b) (j : ℕ) : coeff j (taylor h x f) = 0 ↔ iteratedDeriv j g x = 0 := by
    rw [coeff_taylor h x f (hg.contDiffAt.of_le (mod_cast le_top)) hgf, div_eq_zero_iff,
      or_iff_left (Nat.cast_ne_zero.2 j.factorial_ne_zero)]
  change taylorPair h f = 0 ↔ _
  rw [Prod.ext_iff, PowerSeries.ext_iff, PowerSeries.ext_iff, ← forall_and]
  exact forall_congr' fun j ↦ and_congr (hj _ j) (hj _ j)

/-- The extension by zero of an element of the ideal is smooth on the line and flat outside the open
interval. -/
theorem exists_mem_flatFunctions (h : a < b) {f : smoothExt a b} (hf : f ∈ intervalFlatIdeal h) :
    ∃ F ∈ flatFunctions (Ioo a b)ᶜ, ∀ x : Icc a b, F x = f.1 x := by
  obtain ⟨g, hg, hgf⟩ := smoothExt.exists_contDiff_eqOn f
  have h₁ := (mem_intervalFlatIdeal_iff h hg hgf).1 hf
  have h₂ (j : ℕ) (x : ℝ) (hx : x ∈ frontier (Icc a b)) : iteratedDeriv j g x = 0 := by
    rw [frontier_Icc h.le] at hx
    rcases hx with rfl | rfl
    exacts [(h₁ j).1, (h₁ j).2]
  refine ⟨(Icc a b).indicator g, mem_flatFunctions_real.2 ⟨contDiff_indicator hg h₂,
    fun j x hx ↦ ?_⟩, fun x ↦ (indicator_of_mem x.2 g).trans (hgf x)⟩
  rw [iteratedDeriv_indicator hg h₂, indicator_apply_eq_zero]
  intro hx'
  refine h₂ j x ?_
  rw [frontier_Icc h.le]
  by_contra hx''
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hx''
  exact hx ⟨hx'.1.lt_of_ne' hx''.1, hx'.2.lt_of_ne hx''.2⟩

theorem ofContDiff_mem_intervalFlatIdeal (h : a < b) {F : ℝ → ℂ}
    (hF : F ∈ flatFunctions (Ioo a b)ᶜ) : smoothExt.ofContDiff F hF.1 ∈ intervalFlatIdeal h :=
  (mem_intervalFlatIdeal_iff h hF.1 fun _ ↦ rfl).2 fun j ↦
    ⟨(mem_flatFunctions_real.1 hF).2 j a fun h' ↦ lt_irrefl a h'.1,
      (mem_flatFunctions_real.1 hF).2 j b fun h' ↦ lt_irrefl b h'.2⟩

/-- Countably many elements of the ideal have a common factor `ρ` in the ideal, and the
multiplication by `ρ` is injective on the ideal. -/
theorem exists_common_factor (h : a < b) {ι : Type*} [Countable ι] (f : ι → intervalFlatIdeal h) :
    ∃ ρ : intervalFlatIdeal h, (∀ g, ρ * g = 0 → g = 0) ∧ ∀ ℓ, ∃ g, ρ * g = f ℓ := by
  choose F hF hFf using fun ℓ ↦ exists_mem_flatFunctions h (f ℓ).2
  obtain ⟨ρ, hρ, -, hρC, hρf, -, hq⟩ := exists_flat_divisor_base isOpen_Ioo.isClosed_compl
    (fun ℓ ↦ (hF ℓ).1) fun ℓ ↦ (hF ℓ).2
  have hρ₀ (x : ℝ) (hx : x ∈ Ioo a b) : (ρ x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 fun h' ↦ (hρC x).1 h' hx
  -- an element of the ideal vanishes at the endpoints
  have h₀ (g : intervalFlatIdeal h) (x : Icc a b) (hx : (x : ℝ) ∉ Ioo a b) : g.1.1 x = 0 := by
    obtain ⟨G, hG, hGg⟩ := exists_mem_flatFunctions h g.2
    rw [← hGg x]
    exact hG.2.eq_zero hx
  refine ⟨⟨_, ofContDiff_mem_intervalFlatIdeal h (F := fun x ↦ (ρ x : ℂ))
    ⟨Complex.ofRealCLM.contDiff.comp hρ, hρf.ofReal hρ⟩⟩, fun g hg ↦ ?_, fun ℓ ↦
      ⟨⟨_, ofContDiff_mem_intervalFlatIdeal h (hq ℓ 1)⟩, ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    by_cases hx : (x : ℝ) ∈ Ioo a b
    · have h₁ : (ρ x : ℂ) * g.1.1 x = 0 :=
        congrFun (congrArg (fun f : intervalFlatIdeal h ↦ f.1.1) hg) x
      exact (mul_eq_zero.1 h₁).resolve_left (hρ₀ x hx)
    · exact h₀ g x hx
  · refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    change (ρ x : ℂ) * (ρ x ^ 1)⁻¹ • F ℓ x = (f ℓ).1.1 x
    rw [hFf ℓ x]
    by_cases hx : (x : ℝ) ∈ Ioo a b
    · rw [pow_one, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (hρ₀ x hx)]
    · rw [h₀ (f ℓ) x hx, smul_zero, mul_zero]

/-- **Lemma A.2**, second part: the ideal `I_fl` of the functions in `C^∞_ext([a, b]; ℂ)` which are
flat at both endpoints is H-unital over every field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_intervalFlatIdeal {k : Type*} [Field k] [Algebra k ℂ] (h : a < b) :
    IsHUnital k (intervalFlatIdeal h) :=
  isHUnital_of_leftFactor fun s ↦
    let ⟨ρ, hρ, hf⟩ := exists_common_factor h fun f : s ↦ f.1
    ⟨ρ, hρ, fun d hd ↦ hf ⟨d, hd⟩⟩

end Interval

/-- The endpoint-flat ideal of a family of intervals `[a i, b i]` with `a i < b i` is H-unital. -/
theorem isHUnital_flatIdeal {k : Type*} [Field k] [Algebra k ℂ] {ι : Type*} {a b : ι → ℝ}
    (h : ∀ i, a i < b i) : IsHUnital k (flatIdeal h) := by
  refine isHUnital_of_leftFactor fun s ↦ ?_
  choose ρ hρ hf using fun i ↦ exists_common_factor (h i)
    fun f : s ↦ (⟨f.1.1 i, congrFun f.1.2 i⟩ : intervalFlatIdeal (h i))
  refine ⟨⟨fun i ↦ (ρ i).1, funext fun i ↦ (ρ i).2⟩, fun g hg ↦ ?_, fun f hfs ↦ ?_⟩
  · refine Subtype.ext (funext fun i ↦ ?_)
    have h₁ := hρ i ⟨g.1 i, congrFun g.2 i⟩
      (Subtype.ext (congrFun (congrArg (fun f : flatIdeal h ↦ f.1) hg) i))
    exact congrArg Subtype.val h₁
  · choose g hg using fun i ↦ hf i ⟨f, hfs⟩
    exact ⟨⟨fun i ↦ (g i).1, funext fun i ↦ (g i).2⟩,
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (hg i))⟩

end HUnital
