module

public import Resolution.Quadratic.Calculus
public import Resolution.Quadratic.Main

/-!
# Nonzero brackets of higher syzygies

In the exterior dg model of a quadratic-orbit family on `V × ℝⁿ` the term of degree `-i` is `⋀ⁱ⁺²`.
If the rank of the forms is at least `n - 1`, the model is a resolution of the foliation, and its
elements of negative degree are the higher syzygies. For `n ≥ 5` not all of their brackets are zero.
If the forms are diagonal with the entries `bᵢ`, then

  `[e₀ ∧ e₁ ∧ e₂, e₀ ∧ e₃ ∧ e₄] = b₀ e₁ ∧ e₂ ∧ e₃ ∧ e₄`

for standard basis vectors `e₀, …, e₄` with different indices, where `b₀` is the entry with the
index of `e₀` (the example after Proposition 9.3 of the paper, where the indices start at one). Both
arguments of the bracket have the degree `-1`. If `b₀(s) ≠ 0`, this bracket survives the restriction
to the zero section near `(s, 0)`, where the differential and the anchor vanish.

The restriction is expressed by ideals of the ring of smooth germs at a point `(s, 0)`. Let `L` be
the module of the dg model, that is, the sum of the exterior powers of degree at least two. Let `I`
be the ideal of the germs that vanish on the zero section, and let `𝔪` be the maximal ideal. The
elements of `I L` are those that vanish on the zero section near the point, and the elements of
`𝔪 L` are those that vanish at the point. The differential takes values in `I L`, and the bracket
above belongs to `𝔪 L` only if `b₀(s) = 0`. More generally, let `n ≥ 5`, and let a family of
symmetric forms be different from zero at `s`. Then an orthogonal basis for the form at `s` gives
two elements of degree `-1` whose bracket does not belong to `𝔪 L`.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace
open scoped Matrix

namespace Resolution

/-! ### Exterior elements modulo an ideal -/

section Exterior

variable {R : Type} [CommRing R] {n k : ℕ} {J : Ideal R}

/-- Let a linear map send the vectors `w₀, …, wₖ₊₁` of `Rⁿ` to the standard basis vectors, and let
`J` be an ideal of `R`. The multiple `c w₀ ∧ ⋯ ∧ wₖ₊₁` belongs to `J L`, where `L` is
`exteriorTail R n`, if and only if `c` belongs to `J`. -/
private theorem smul_wedge_mem_iff {w : Fin (k + 2) → Fin n → R}
    (f : (Fin n → R) →ₗ[R] Fin (k + 2) → R) (dual : ∀ i, f (w i) = Pi.single i 1) (c : R) :
    c • wedge w ∈ J • (⊤ : Submodule R (exteriorTail R n)) ↔ c ∈ J := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.smul_mem_smul h Submodule.mem_top⟩
  -- the determinant of the values of `f` defines a linear form with the value one at the product
  let φ : exteriorTail R n →ₗ[R] R := ExteriorAlgebra.liftAlternating
    (Pi.single (k + 2) (Matrix.detRowAlternating.compLinearMap f)) ∘ₗ (exteriorTail R n).subtype
  have value : φ (wedge w) = 1 := by
    have one : (fun i ↦ f (w i)) = (1 : Matrix _ _ R) := by
      ext i j
      rw [dual, Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, coe_wedge,
      ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same]
    exact (congrArg Matrix.det one).trans Matrix.det_one
  have le : J • (⊤ : Submodule R (exteriorTail R n)) ≤ Submodule.comap φ J :=
    Submodule.smul_le.mpr fun r hr x _ ↦ by simpa using J.mul_mem_right _ hr
  simpa [value] using le h

/-- The contraction with a covector whose components belong to an ideal `J` maps `⋀ᵏ⁺¹ Rⁿ` to
`J ⋀ᵏ Rⁿ`. -/
private theorem contractLeft_covector_mem {g : Fin n → R} (hg : ∀ i, g i ∈ J)
    {x : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^(k + 1) (Fin n → R)) :
    CliffordAlgebra.contractLeft (covector g) x ∈ J • ⋀[R]^k (Fin n → R) := by
  have sum : covector g = ∑ i, g i • LinearMap.proj i := LinearMap.ext fun v ↦ by
    simp [mul_comm]
  rw [sum, map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem_smul (hg i) (contractLeft_mem _ hx)

end Exterior

/-! ### Strict dg Lie algebroids modulo an ideal -/

section Algebroid

variable {𝕜 R L : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] [AddCommGroup L] [Module R L]
  (A : StrictDGLieAlgebroid 𝕜 R L)

/-- Let `I` be an ideal of the ring that is preserved by the derivations in the image of the anchor
of a strict dg Lie algebroid `L`. Then a bracket belongs to `I L` if one of its arguments belongs to
`I L`. -/
private theorem bracket_mem_smul_top {I : Ideal R} (hI : ∀ a, ∀ r ∈ I, A.anchor a r ∈ I) (a : L)
    {x : L} (hx : x ∈ I • (⊤ : Submodule R L)) :
    A.bracket a x ∈ I • (⊤ : Submodule R L) ∧ A.bracket x a ∈ I • (⊤ : Submodule R L) := by
  have right (a : L) {x : L} (hx : x ∈ I • (⊤ : Submodule R L)) :
      A.bracket a x ∈ I • (⊤ : Submodule R L) := by
    induction hx using Submodule.smul_induction_on' with
    | smul r hr x _ =>
      rw [A.leibniz]
      exact add_mem (Submodule.smul_mem_smul hr Submodule.mem_top)
        (Submodule.smul_mem_smul (hI a r hr) Submodule.mem_top)
    | add x _ x' _ hx hx' =>
      rw [map_add]
      exact add_mem hx hx'
  refine ⟨right a hx, ?_⟩
  -- the other case follows by skew symmetry, because `x` is a sum of homogeneous elements of `I L`
  induction a using A.induction_part with
  | zero => simp
  | add a a' ha ha' =>
    rw [map_add]
    exact add_mem ha ha'
  | part j a ha =>
    rw [← A.isInternal.submodule_iSup_eq_top, Submodule.smul_iSup] at hx
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x x' _ _ hx hx' =>
      rw [map_add, AddMonoidHom.add_apply]
      exact add_mem hx hx'
    | mem i x hx =>
      have le : I • A.part i ≤ I • (⊤ : Submodule R L) := smul_mono_right I le_top
      rw [A.skew ha (Submodule.smul_le_right hx)]
      exact neg_mem (Submodule.smul_mem _ _ (right a (le hx)))

end Algebroid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)} {b : Fin n → smoothOn V} {s : V} {y : Coord n}

/-! ### Germs that vanish at a point or on the zero section -/

/-- The restriction of the germ of a function to the zero section is zero if and only if the
function vanishes at the points of the zero section near the given one. -/
private theorem zeroSection_germAt_eq_zero_iff {f : E × Coord n → ℝ} {s : E}
    (hf : SmoothNear f (s, 0)) :
    zeroSection s n (germAt hf) = 0 ↔ ∀ᶠ t in 𝓝 s, f (t, 0) = 0 :=
  germAt_eq_iff (hf := hf.comp (q := fun t : E ↦ (t, (0 : Coord n)))
    (.of_contDiff (contDiff_id.prodMk contDiff_const))) (hg := .const 0)

/-- The germs that vanish on the zero section vanish at the point. -/
theorem ker_zeroSection_le_vanishingIdeal (s : E) (n : ℕ) :
    RingHom.ker (zeroSection s n) ≤ vanishingIdeal (s, (0 : Coord n)) := fun g hg ↦ by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  exact ((zeroSection_germAt_eq_zero_iff hf).mp hg).self_of_nhds

/-- The germ at a point of the tube of a function of the parameter is zero if and only if the
function vanishes near the parameter. -/
private theorem toGerm_C_eq_zero_iff (f : smoothOn V) (s : V) (y : Coord n) :
    toGerm s y (C f) = 0 ↔ ∀ᶠ t in 𝓝 s, f.1 t = 0 := by
  rw [toGerm_apply]
  refine (germAt_eq_iff (hg := .const 0)).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have cont : Continuous fun t : V ↦ ((t : E), y) := by fun_prop
    filter_upwards [cont.continuousAt.eventually h] with t ht
    rwa [value_C f t.2] at ht
  · obtain ⟨W, hW, sub⟩ := (mem_nhds_subtype _ _ _).mp h
    filter_upwards [continuousAt_fst.preimage_mem_nhds hW, (isOpen_tube V n).mem_nhds s.2]
      with x hx mem
    exact (value_C f mem).trans (sub hx)

/-- The germ at a point of the tube of a function of the parameter vanishes at the point if and only
if the function vanishes at the parameter. -/
private theorem toGerm_C_mem_vanishingIdeal_iff (f : smoothOn V) (s : V) (y : Coord n) :
    toGerm s y (C f) ∈ vanishingIdeal ((s : E), y) ↔ f.1 s = 0 :=
  (germAt_mem_vanishingIdeal (hf := smoothNear_value (C f) s y)).trans
    (by rw [value_C f (x := ((s : E), y)) s.2])

/-- The germ at a point of the zero section of a function of the parameter vanishes on the zero
section if and only if the function vanishes near the parameter. -/
private theorem toGerm_C_mem_ker_zeroSection_iff (f : smoothOn V) (s : V) :
    toGerm s 0 (C f) ∈ RingHom.ker (zeroSection (s : E) n) ↔ ∀ᶠ t in 𝓝 s, f.1 t = 0 := by
  refine (zeroSection_germAt_eq_zero_iff (smoothNear_value (C f) s 0)).trans ?_
  rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq s]
  exact eventually_map.trans (eventually_congr
    (.of_forall fun t ↦ iff_of_eq (congrArg (· = 0) (value_C f (x := ((t : E), 0)) t.2))))

/-! ### Brackets of products of three vectors with a common factor -/

section Bracket

variable {A : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), y))
    (exteriorTail (SmoothGerm ((s : E), y)) n)}

/-- In the dg model the product of `k + 2` vectors has the degree `-k`. -/
theorem IsQuadraticModel.wedge_mem_part (h : IsQuadraticModel B s y A) {k : ℕ}
    (u : Fin (k + 2) → Fin n → SmoothGerm ((s : E), y)) : wedge u ∈ A.part k := by
  rw [h.part_eq]
  exact (exteriorPower.ιMulti _ (k + 2) u).2

/-- If five indices are different, then the last four of them are different. -/
private theorem injective_last {ι : Type} {e : Fin 5 → ι} (he : Function.Injective e) :
    Function.Injective ![e 1, e 2, e 3, e 4] := by
  have last : ![e 1, e 2, e 3, e 4] = e ∘ Fin.succ := by
    funext k
    fin_cases k <;> rfl
  exact last ▸ he.comp (Fin.succ_injective 4)

/-- Let `(uᵢ)` be a family of basic sections that is orthogonal modulo an ideal `J`: the germs of
the functions `B(uᵢ, uⱼ)` with `i ≠ j` belong to `J`. Let `u₀, …, u₄` be members of the family with
different indices. Then the bracket of `u₀ ∧ u₁ ∧ u₂` and `u₀ ∧ u₃ ∧ u₄` is
`B(u₀, u₀) u₁ ∧ u₂ ∧ u₃ ∧ u₄` modulo `J L`, where `L` is the module of the dg model. For `J = 0`
this is an equation. For the maximal ideal it gives the value of the bracket at the point, and the
`uᵢ` only have to be orthogonal at the parameter `s`. This is the assumption of the example after
Proposition 9.3, where the form is diagonal at one fibre. -/
theorem IsQuadraticModel.bracket_sub_mem (h : IsQuadraticModel B s y A)
    {J : Ideal (SmoothGerm ((s : E), y))} {ι : Type} {u : ι → Fin n → smoothOn V}
    (orth : ∀ i j, i ≠ j → toGerm s y (C (u i ⬝ᵥ B *ᵥ u j)) ∈ J) {e : Fin 5 → ι}
    (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ basicSection (u (![e 0, e 1, e 2] k)) s y)
        (wedge fun k ↦ basicSection (u (![e 0, e 3, e 4] k)) s y) -
      toGerm s y (C (u (e 0) ⬝ᵥ B *ᵥ u (e 0))) •
        wedge (fun k ↦ basicSection (u (![e 1, e 2, e 3, e 4] k)) s y) ∈
      J • (⊤ : Submodule (SmoothGerm ((s : E), y)) (exteriorTail _ n)) := by
  -- the product of the remaining vectors in the summand with `i = j = 0`
  have first : ExteriorAlgebra.ιMulti (SmoothGerm ((s : E), y)) 2
      (fun k ↦ basicSection ((0 : Fin 3).removeNth (fun k ↦ u (![e 0, e 1, e 2] k)) k) s y) *
        ExteriorAlgebra.ιMulti (SmoothGerm ((s : E), y)) 2
          (fun k ↦ basicSection ((0 : Fin 3).removeNth (fun k ↦ u (![e 0, e 3, e 4] k)) k) s y) =
      wedge fun k ↦ basicSection (u (![e 1, e 2, e 3, e 4] k)) s y := by
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti, coe_wedge]
    congr 1
    funext k
    fin_cases k <;> rfl
  -- in the other summands the form is evaluated at two different members of the family
  have ne : ∀ p : Fin 3 × Fin 3, p ≠ (0, 0) → ![e 0, e 1, e 2] p.1 ≠ ![e 0, e 3, e 4] p.2 := by
    rintro ⟨i, j⟩ ne
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ne
      | exact he.ne (by decide)
  rw [Submodule.mem_smul_top_iff, Submodule.coe_sub, Submodule.coe_smul,
    h.bracket_eq (p := 1) (q := 1) (fun k ↦ u (![e 0, e 1, e 2] k))
      fun k ↦ u (![e 0, e 3, e 4] k),
    ← Fintype.sum_prod_type', ← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0)), first]
  simp only [Fin.val_zero, add_zero, Nat.reduceAdd, neg_one_sq, one_mul, Matrix.cons_val_zero,
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem_smul
    (J.mul_mem_left _ (orth _ _ (ne p (Finset.ne_of_mem_erase hp)))) ?_
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact (wedge _).2

/-- If a linear map sends the members of the family in `IsQuadraticModel.bracket_sub_mem` to the
standard basis vectors, then the bracket there belongs to `J L` if and only if the germ of
`B(u₀, u₀)` belongs to `J`. -/
private theorem IsQuadraticModel.bracket_mem_iff (h : IsQuadraticModel B s y A)
    {J : Ideal (SmoothGerm ((s : E), y))} {ι : Type} [DecidableEq ι] {u : ι → Fin n → smoothOn V}
    (orth : ∀ i j, i ≠ j → toGerm s y (C (u i ⬝ᵥ B *ᵥ u j)) ∈ J)
    {f : (Fin n → SmoothGerm ((s : E), y)) →ₗ[SmoothGerm ((s : E), y)]
      ι → SmoothGerm ((s : E), y)}
    (dual : ∀ i, f (basicSection (u i) s y) = Pi.single i 1) {e : Fin 5 → ι}
    (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ basicSection (u (![e 0, e 1, e 2] k)) s y)
        (wedge fun k ↦ basicSection (u (![e 0, e 3, e 4] k)) s y) ∈
      J • (⊤ : Submodule (SmoothGerm ((s : E), y)) (exteriorTail _ n)) ↔
        toGerm s y (C (u (e 0) ⬝ᵥ B *ᵥ u (e 0))) ∈ J := by
  have mem := h.bracket_sub_mem orth he
  rw [← smul_wedge_mem_iff (LinearMap.funLeft _ _ ![e 1, e 2, e 3, e 4] ∘ₗ f) fun i ↦ ?_]
  · exact ⟨fun a ↦ (Submodule.sub_mem_iff_right _ a).mp mem,
      fun a ↦ (Submodule.sub_mem_iff_left _ a).mp mem⟩
  · funext j
    rw [LinearMap.comp_apply, dual, LinearMap.funLeft_apply]
    simp only [Pi.single_apply, (injective_last he).eq_iff]

/-- **A bracket of higher syzygies** (the example after Proposition 9.3, at the germs at a point of
the tube). Let the forms be diagonal with the entries `bᵢ`, and let `e₀, …, e₄` be standard basis
vectors with different indices. Then the bracket of `e₀ ∧ e₁ ∧ e₂` and `e₀ ∧ e₃ ∧ e₄` is
`b₀ e₁ ∧ e₂ ∧ e₃ ∧ e₄`, where `b₀` is the entry with the index of `e₀`. For the family
`diag(1, …, 1, a)` with an arbitrary smooth function `a` this entry is one, unless `e₀` is the last
standard basis vector. In the statement `e i` is the index of the vector `eᵢ`. By
`IsQuadraticModel.wedge_mem_part` the two arguments of the bracket have the degree `-1`, and the
bracket has the degree `-2`. -/
theorem IsQuadraticModel.bracket_diagonal (h : IsQuadraticModel (Matrix.diagonal b) s y A)
    {e : Fin 5 → Fin n} (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ Pi.single (![e 0, e 1, e 2] k) 1)
        (wedge fun k ↦ Pi.single (![e 0, e 3, e 4] k) 1) =
      toGerm s y (C (b (e 0))) • wedge fun k ↦ Pi.single (![e 1, e 2, e 3, e 4] k) 1 := by
  have mem := h.bracket_sub_mem (J := ⊥) (u := fun i ↦ Pi.single i 1)
    (fun i j hij ↦ by simp [hij.symm]) he
  simpa [basicSection_single, sub_eq_zero] using mem

/-- The bracket of `IsQuadraticModel.bracket_diagonal` belongs to `J L`, where `J` is an ideal and
`L` is the module of the dg model, if and only if the germ of `b₀` belongs to `J`. -/
theorem IsQuadraticModel.bracket_diagonal_mem_iff (h : IsQuadraticModel (Matrix.diagonal b) s y A)
    {e : Fin 5 → Fin n} (he : Function.Injective e) (J : Ideal (SmoothGerm ((s : E), y))) :
    A.bracket (wedge fun k ↦ Pi.single (![e 0, e 1, e 2] k) 1)
        (wedge fun k ↦ Pi.single (![e 0, e 3, e 4] k) 1) ∈
      J • (⊤ : Submodule (SmoothGerm ((s : E), y)) (exteriorTail _ n)) ↔
        toGerm s y (C (b (e 0))) ∈ J := by
  have iff := h.bracket_mem_iff (J := J) (u := fun i ↦ Pi.single i 1) (f := LinearMap.id)
    (fun i j hij ↦ by simp [hij.symm]) (basicSection_single · s y) he
  simpa [basicSection_single] using iff

/-- The bracket of `IsQuadraticModel.bracket_diagonal` is zero if and only if `b₀` vanishes near
`s`. In particular it is not zero if `b₀(s) ≠ 0`. -/
theorem IsQuadraticModel.bracket_diagonal_eq_zero_iff
    (h : IsQuadraticModel (Matrix.diagonal b) s y A) {e : Fin 5 → Fin n}
    (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ Pi.single (![e 0, e 1, e 2] k) 1)
        (wedge fun k ↦ Pi.single (![e 0, e 3, e 4] k) 1) = 0 ↔
      ∀ᶠ t in 𝓝 s, (b (e 0)).1 t = 0 := by
  rw [← toGerm_C_eq_zero_iff _ s y, ← Ideal.mem_bot, ← h.bracket_diagonal_mem_iff he,
    Submodule.bot_smul, Submodule.mem_bot]

/-- The bracket of `IsQuadraticModel.bracket_diagonal` belongs to `𝔪 L`, where `𝔪` is the maximal
ideal of the ring of smooth germs at `(s, y)` and `L` is the module of the dg model, if and only if
`b₀(s) = 0`. -/
theorem IsQuadraticModel.bracket_diagonal_mem_vanishingIdeal_iff
    (h : IsQuadraticModel (Matrix.diagonal b) s y A) {e : Fin 5 → Fin n}
    (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ Pi.single (![e 0, e 1, e 2] k) 1)
        (wedge fun k ↦ Pi.single (![e 0, e 3, e 4] k) 1) ∈ vanishingIdeal ((s : E), y) •
      (⊤ : Submodule (SmoothGerm ((s : E), y)) (exteriorTail _ n)) ↔ (b (e 0)).1 s = 0 :=
  (h.bracket_diagonal_mem_iff he _).trans (toGerm_C_mem_vanishingIdeal_iff _ s y)

/-- If the germs of the components of the covector `B(ξ, ·)` belong to an ideal `J`, then the
differential takes values in `J L`, where `L` is the module of the dg model. -/
private theorem IsQuadraticModel.d_mem_smul_top (h : IsQuadraticModel B s y A)
    {J : Ideal (SmoothGerm ((s : E), y))} (hJ : ∀ i, toGerm s y (gradient B i) ∈ J)
    (a : exteriorTail (SmoothGerm ((s : E), y)) n) :
    A.d a ∈ J • (⊤ : Submodule (SmoothGerm ((s : E), y)) (exteriorTail _ n)) := by
  induction a using A.induction_part with
  | zero => simp
  | add a a' ha ha' =>
    rw [map_add]
    exact add_mem ha ha'
  | part i a ha =>
    cases i with
    | zero =>
      rw [A.d_zero ha]
      exact zero_mem _
    | succ i =>
      rw [Submodule.mem_smul_top_iff, h.d_eq i a ha]
      rw [h.part_eq] at ha
      exact smul_mono_right J (exteriorPower_le_exteriorTail _ n (Nat.le_add_left 2 i))
        (contractLeft_covector_mem hJ ha)

end Bracket

/-! ### The zero section -/

section ZeroSection

variable {A : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), (0 : Coord n)))
    (exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n)}

/-- The differential vanishes on the zero section: at a point `(s, 0)` it takes values in `I L`,
where `I` is the ideal of the germs that vanish on the zero section and `L` is the module of the dg
model. -/
theorem IsQuadraticModel.d_mem_zeroSection (h : IsQuadraticModel B s 0 A)
    (a : exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n) :
    A.d a ∈ RingHom.ker (zeroSection (s : E) n) •
      (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) := by
  refine h.d_mem_smul_top
    (fun i ↦ (zeroSection_germAt_eq_zero_iff (smoothNear_value _ s 0)).mpr ?_) a
  filter_upwards [V.isOpen.mem_nhds s.2] with t ht
  simp [value_gradient B i (x := (t, 0)) ht]

/-- At a point `(s, 0)` the differential takes values in `𝔪 L`, where `𝔪` is the maximal ideal of
the ring of smooth germs and `L` is the module of the dg model. -/
theorem IsQuadraticModel.d_mem_vanishingIdeal (h : IsQuadraticModel B s 0 A)
    (a : exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n) :
    A.d a ∈ vanishingIdeal ((s : E), (0 : Coord n)) •
      (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) :=
  Submodule.smul_mono_left (ker_zeroSection_le_vanishingIdeal (s : E) n) (h.d_mem_zeroSection a)

/-- The anchor vanishes on the zero section: at a point `(s, 0)` its derivations take values in the
ideal of the germs that vanish on the zero section. -/
theorem IsQuadraticModel.anchor_mem_zeroSection (h : IsQuadraticModel B s 0 A)
    (a : exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n)
    (g : SmoothGerm ((s : E), (0 : Coord n))) :
    A.anchor a g ∈ RingHom.ker (zeroSection (s : E) n) := by
  induction a using A.induction_part with
  | zero => simp
  | add a a' ha ha' =>
    rw [map_add]
    exact add_mem ha ha'
  | part i a ha =>
    cases i with
    | succ i => simp [A.anchor_zero ha]
    | zero =>
      -- the anchor is the derivation along a field that is a combination of the fields `Xᵢⱼ`
      rw [h.part_eq] at ha
      obtain ⟨Y, hY, eY, eq⟩ := h.anchor_eq ⟨a, ha⟩
      obtain ⟨f, hf, rfl⟩ := exists_germAt g
      have mem : (Y : Germ (𝓝 ((s : E), (0 : Coord n))) (E × Coord n)) ∈
          quadraticModule B ((s : E), 0) := by
        rw [eY, ← range_quadraticAnchor]
        exact ⟨_, rfl⟩
      obtain ⟨c, -, hc⟩ := mem_generated_iff.mp mem
      have cont : Continuous fun t : E ↦ (t, (0 : Coord n)) := by fun_prop
      refine (congrArg (zeroSection (s : E) n) (DFunLike.congr_fun eq (germAt hf))).trans
        ((zeroSection_germAt_eq_zero_iff (hf.fderiv_apply hY)).mpr ?_)
      filter_upwards [cont.continuousAt.eventually hc, V.isOpen.mem_nhds s.2] with t ht hV
      have zero : Y (t, 0) = 0 := by
        rw [ht]
        simp [quadraticField, value_gradient B _ (x := (t, 0)) hV]
      rw [zero, map_zero]

/-- The bracket descends to the zero section: at a point `(s, 0)` a bracket belongs to `I L` if one
of its arguments belongs to `I L`, where `I` is the ideal of the germs that vanish on the zero
section and `L` is the module of the dg model. -/
theorem IsQuadraticModel.bracket_mem_zeroSection (h : IsQuadraticModel B s 0 A)
    (a : exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n)
    {x : exteriorTail (SmoothGerm ((s : E), (0 : Coord n))) n}
    (hx : x ∈ RingHom.ker (zeroSection (s : E) n) •
      (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n))) :
    A.bracket a x ∈ RingHom.ker (zeroSection (s : E) n) •
        (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) ∧
      A.bracket x a ∈ RingHom.ker (zeroSection (s : E) n) •
        (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) :=
  bracket_mem_smul_top A (fun a r _ ↦ h.anchor_mem_zeroSection a r) a hx

/-- At a point `(s, 0)` the bracket of `IsQuadraticModel.bracket_diagonal` belongs to `I L`, where
`I` is the ideal of the germs that vanish on the zero section and `L` is the module of the dg model,
if and only if `b₀` vanishes near `s`. -/
theorem IsQuadraticModel.bracket_diagonal_mem_zeroSection_iff
    (h : IsQuadraticModel (Matrix.diagonal b) s 0 A) {e : Fin 5 → Fin n}
    (he : Function.Injective e) :
    A.bracket (wedge fun k ↦ Pi.single (![e 0, e 1, e 2] k) 1)
        (wedge fun k ↦ Pi.single (![e 0, e 3, e 4] k) 1) ∈ RingHom.ker (zeroSection (s : E) n) •
      (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) ↔
        ∀ᶠ t in 𝓝 s, (b (e 0)).1 t = 0 :=
  (h.bracket_diagonal_mem_iff he _).trans (toGerm_C_mem_ker_zeroSection_iff _ s)

/-- **Nonzero brackets of higher syzygies on the zero section.** Let `B` be a family of symmetric
forms on `ℝⁿ`, `n ≥ 5`, with `B(s) ≠ 0`. Then at the point `(s, 0)` there are two elements of degree
`-1` whose bracket does not belong to `𝔪 L`, where `𝔪` is the maximal ideal of the ring of smooth
germs and `L` is the module of the dg model. -/
theorem IsQuadraticModel.exists_bracket_notMem (h : IsQuadraticModel B s 0 A) (hn : 5 ≤ n)
    (sym : B.IsSymm) (hB : B.map (evalAt s) ≠ 0) :
    ∃ a ∈ A.part 1, ∃ a' ∈ A.part 1, A.bracket a a' ∉ vanishingIdeal ((s : E), (0 : Coord n)) •
      (⊤ : Submodule (SmoothGerm ((s : E), (0 : Coord n))) (exteriorTail _ n)) := by
  -- an orthogonal basis for the form at `s`, and a member of it at which the form is not zero
  let β : LinearMap.BilinForm ℝ (Fin n → ℝ) := (B.map (evalAt s)).toBilin'
  have symm : LinearMap.IsSymm β := LinearMap.BilinForm.isSymm_iff.mp
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (sym.map _))
  obtain ⟨v, orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis symm
  obtain ⟨i₀, h₀⟩ : ∃ i, β (v i) (v i) ≠ 0 := by
    by_contra! zero
    refine hB (Matrix.toBilin'.injective ((LinearMap.BilinForm.ext_basis v fun i j ↦ ?_).trans
      (map_zero _).symm))
    obtain rfl | ne := eq_or_ne i j
    · simpa using zero i
    · simpa using orth ne
  -- five different indices, the first of which is `i₀`
  have rank : 5 ≤ Module.finrank ℝ (Fin n → ℝ) := by simpa using hn
  let e := Equiv.swap (Fin.castLE rank 0) i₀ ∘ Fin.castLE rank
  have he : Function.Injective e := (Equiv.injective _).comp (Fin.castLE_injective rank)
  have e₀ : e 0 = i₀ := Equiv.swap_apply_left _ _
  -- the members of the basis as constant sections
  let u (i) (k : Fin n) : smoothOn V := algebraMap ℝ (smoothOn V) (v i k)
  have value (i j) : (u i ⬝ᵥ B *ᵥ u j).1 s = β (v i) (v j) := by
    rw [Matrix.toBilin'_apply']
    refine (RingHom.map_dotProduct (evalAt s : smoothOn V →+* ℝ) _ _).trans
      (congrArg (v i ⬝ᵥ ·) (funext fun k ↦ ?_))
    exact RingHom.map_mulVec (evalAt s : smoothOn V →+* ℝ) B (u j) k
  -- the coordinates with respect to the basis, over the ring of smooth germs
  let φ : ℝ →+* SmoothGerm ((s : E), (0 : Coord n)) :=
    (toGerm s 0).comp (C.comp (algebraMap ℝ (smoothOn V)))
  have dual (i) : ((LinearMap.toMatrix' v.equivFun.toLinearMap).map φ).mulVecLin
      (basicSection (u i) s 0) = Pi.single i 1 := by
    funext j
    refine (RingHom.map_mulVec φ _ (v i) j).symm.trans ?_
    rw [LinearMap.toMatrix'_mulVec]
    simp [Pi.single_apply, eq_comm, apply_ite φ]
  have iff := h.bracket_mem_iff (J := vanishingIdeal ((s : E), (0 : Coord n))) (u := u)
    (fun i j hij ↦ (toGerm_C_mem_vanishingIdeal_iff _ s 0).mpr ((value i j).trans (orth hij)))
    dual he
  refine ⟨_, h.wedge_mem_part _, _, h.wedge_mem_part _, iff.not.mpr ?_⟩
  rwa [toGerm_C_mem_vanishingIdeal_iff, value, e₀]

end ZeroSection

end Resolution
