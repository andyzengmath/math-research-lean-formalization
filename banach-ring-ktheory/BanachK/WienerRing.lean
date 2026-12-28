module

public import BanachK.KNegOne
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The Wiener ring of a normed ring

For a normed ring `E`, the `ℓ¹` norm `‖∑ aₙ zⁿ‖ = ∑ ‖aₙ‖` makes `E[z, z⁻¹]` a normed ring. Its
completion `Wiener E` is the ring of absolutely summable Laurent series over the completion of `E`.
For complete `E` this is `ℓ¹(ℤ, E)`.

For a set `S` of exponents, `trunc S` keeps the terms with exponent in `S`. It does not increase
norms. We use three subrings of `Wiener E`:

* `Wiener.nonneg E`, the series in nonnegative powers of `z`;
* `Wiener.nonpos E`, the series in nonpositive powers of `z`;
* `Wiener.bddBelow E`, the series with finitely many negative powers of `z`.

The first two are closed. When `E` is complete, a series in `Wiener.nonpos E` with finitely many
terms is a polynomial in `z⁻¹` (`Wiener.exists_toWiener_negInclusion_eq`).
-/

@[expose] public section

namespace BanachK

open Polynomial LaurentPolynomial UniformSpace

universe u

variable {E : Type u} [NormedRing E]

section Norm

/-- The `ℓ¹` norm of a Laurent polynomial. -/
noncomputable def laurentNorm (f : E[T;T⁻¹]) : ℝ := f.coeff.sum fun _ a ↦ ‖a‖

theorem laurentNorm_eq_sum (f : E[T;T⁻¹]) {s : Finset ℤ} (hs : f.coeff.support ⊆ s) :
    laurentNorm f = ∑ n ∈ s, ‖f.coeff n‖ :=
  Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ norm_zero

theorem laurentNorm_zero : laurentNorm (0 : E[T;T⁻¹]) = 0 := by simp [laurentNorm]

theorem laurentNorm_single (n : ℤ) (a : E) : laurentNorm (.single n a : E[T;T⁻¹]) = ‖a‖ :=
  Finsupp.sum_single_index norm_zero

theorem laurentNorm_add_le (f g : E[T;T⁻¹]) :
    laurentNorm (f + g) ≤ laurentNorm f + laurentNorm g := by
  classical
  rw [laurentNorm_eq_sum (f + g) (s := f.coeff.support ∪ g.coeff.support) Finsupp.support_add,
    laurentNorm_eq_sum f Finset.subset_union_left, laurentNorm_eq_sum g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ norm_add_le _ _

theorem laurentNorm_mul_le (f g : E[T;T⁻¹]) :
    laurentNorm (f * g) ≤ laurentNorm f * laurentNorm g := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (h : ι → E[T;T⁻¹]),
      laurentNorm (∑ i ∈ s, h i) ≤ ∑ i ∈ s, laurentNorm (h i) := fun s h ↦
    Finset.le_sum_of_subadditive _ laurentNorm_zero.le laurentNorm_add_le _ _
  calc laurentNorm (f * g)
      = laurentNorm (∑ n ∈ f.coeff.support, ∑ m ∈ g.coeff.support,
          (.single (n + m) (f.coeff n * g.coeff m) : E[T;T⁻¹])) := by
        rw [AddMonoidAlgebra.mul_def]; rfl
    _ ≤ ∑ n ∈ f.coeff.support, ∑ m ∈ g.coeff.support, ‖f.coeff n * g.coeff m‖ := by
        refine (hsum _ _).trans (Finset.sum_le_sum fun n _ ↦ (hsum _ _).trans_eq ?_)
        exact Finset.sum_congr rfl fun m _ ↦ laurentNorm_single _ _
    _ ≤ ∑ n ∈ f.coeff.support, ∑ m ∈ g.coeff.support, ‖f.coeff n‖ * ‖g.coeff m‖ := by
        gcongr
        exact norm_mul_le _ _
    _ = laurentNorm f * laurentNorm g := by
        simp only [laurentNorm, Finsupp.sum, Finset.sum_mul_sum]

/-- The ring `E[z, z⁻¹]` with the `ℓ¹` norm. -/
noncomputable scoped instance instNormedRingLaurent : NormedRing E[T;T⁻¹] := RingNorm.toNormedRing
  { toFun := laurentNorm
    map_zero' := laurentNorm_zero
    add_le' := laurentNorm_add_le
    neg' := fun f ↦ by simp [laurentNorm, Finsupp.sum]
    mul_le' := laurentNorm_mul_le
    eq_zero_of_map_eq_zero' := fun f hf ↦ by
      ext n
      by_contra hn
      have hn' : n ∈ f.coeff.support := by simpa using hn
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).1 hf n hn'
      exact hn (by simpa using h) }

theorem norm_laurent_eq_sum (f : E[T;T⁻¹]) {s : Finset ℤ} (hs : f.coeff.support ⊆ s) :
    ‖f‖ = ∑ n ∈ s, ‖f.coeff n‖ := laurentNorm_eq_sum f hs

theorem norm_laurent_single (n : ℤ) (a : E) : ‖(.single n a : E[T;T⁻¹])‖ = ‖a‖ :=
  laurentNorm_single n a

theorem norm_coeff_le (f : E[T;T⁻¹]) (n : ℤ) : ‖f.coeff n‖ ≤ ‖f‖ := by
  classical
  rw [norm_laurent_eq_sum f (Finset.subset_insert n _)]
  exact Finset.single_le_sum (f := fun n ↦ ‖f.coeff n‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_insert_self _ _)

theorem continuous_laurent_single (n : ℤ) : Continuous fun a : E ↦ (.single n a : E[T;T⁻¹]) :=
  AddMonoidHomClass.continuous_of_bound (AddMonoidAlgebra.singleAddHom n : E →+ E[T;T⁻¹]) 1
    fun a ↦ by rw [one_mul]; exact (norm_laurent_single n a).le

theorem norm_laurentMap_eq_sum {F : Type*} [NormedRing F] (f : E →+* F) (x : E[T;T⁻¹]) :
    ‖laurentMap f x‖ = ∑ n ∈ x.coeff.support, ‖f (x.coeff n)‖ := by
  rw [norm_laurent_eq_sum (laurentMap f x) (s := x.coeff.support)
    (Finsupp.support_mapRange (hf := map_zero f))]
  simp only [coeff_laurentMap]

theorem norm_laurentMap_le {F : Type*} [NormedRing F] (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (x : E[T;T⁻¹]) : ‖laurentMap f x‖ ≤ ‖x‖ := by
  rw [norm_laurentMap_eq_sum, norm_laurent_eq_sum x subset_rfl]
  exact Finset.sum_le_sum fun n _ ↦ hf _

end Norm

section TruncPoly

open Classical in
/-- The part of a Laurent polynomial with exponents in `S`. -/
noncomputable def truncPoly (S : Set ℤ) : E[T;T⁻¹] →+ E[T;T⁻¹] where
  toFun f := .ofCoeff (f.coeff.filter (· ∈ S))
  map_zero' := by ext n; simp [Finsupp.filter_apply]
  map_add' f g := by ext n; simp [Finsupp.filter_add]

open Classical in
theorem coeff_truncPoly (S : Set ℤ) (f : E[T;T⁻¹]) (n : ℤ) :
    (truncPoly S f).coeff n = if n ∈ S then f.coeff n else 0 := Finsupp.filter_apply _ _ _

theorem norm_truncPoly_le (S : Set ℤ) (f : E[T;T⁻¹]) : ‖truncPoly S f‖ ≤ ‖f‖ := by
  classical
  rw [norm_laurent_eq_sum f subset_rfl, norm_laurent_eq_sum _ (Finset.filter_subset _ _)]
  exact Finset.sum_le_sum fun n _ ↦ by rw [coeff_truncPoly]; split_ifs <;> simp

theorem truncPoly_eq_self {S : Set ℤ} {f : E[T;T⁻¹]} :
    truncPoly S f = f ↔ ∀ n ∉ S, f.coeff n = 0 := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  exact (Finsupp.filter_eq_self_iff _ _).trans (forall_congr' fun _ ↦ not_imp_comm)

theorem truncPoly_truncPoly (S S' : Set ℤ) (f : E[T;T⁻¹]) :
    truncPoly S (truncPoly S' f) = truncPoly (S ∩ S') f := by
  classical
  ext n
  simp only [coeff_truncPoly, Set.mem_inter_iff, ite_and]

theorem truncPoly_mul {S S' S'' : Set ℤ} (h : ∀ a ∈ S, ∀ b ∈ S', a + b ∈ S'') (f g : E[T;T⁻¹]) :
    truncPoly S'' (truncPoly S f * truncPoly S' g) = truncPoly S f * truncPoly S' g := by
  classical
  refine truncPoly_eq_self.2 fun n hn ↦ by_contra fun hn' ↦ hn ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hn'))
  exact h a (Finset.mem_filter.1 ha).2 b (Finset.mem_filter.1 hb).2

theorem laurentMap_truncPoly {F : Type*} [NormedRing F] (f : E →+* F) (S : Set ℤ)
    (x : E[T;T⁻¹]) : laurentMap f (truncPoly S x) = truncPoly S (laurentMap f x) := by
  classical
  ext n
  rw [coeff_laurentMap, coeff_truncPoly, coeff_truncPoly, coeff_laurentMap, apply_ite f, map_zero]

end TruncPoly

variable (E) in
/-- The Wiener ring of `E`, the completion of `E[z, z⁻¹]` in the `ℓ¹` norm. For complete `E` it is
`ℓ¹(ℤ, E)`. -/
abbrev Wiener : Type u := Completion E[T;T⁻¹]

variable (E) in
/-- The inclusion of Laurent polynomials in the Wiener ring. -/
noncomputable def toWiener : E[T;T⁻¹] →+* Wiener E := Completion.coeRingHom

namespace Wiener

@[simp]
theorem norm_toWiener (f : E[T;T⁻¹]) : ‖toWiener E f‖ = ‖f‖ := Completion.norm_coe f

theorem continuous_toWiener : Continuous (toWiener E) := Completion.continuous_coeRingHom

theorem denseRange_toWiener : DenseRange (toWiener E) := Completion.denseRange_coe

theorem toWiener_injective : Function.Injective (toWiener E) := Completion.coe_injective _

/-- A closed property of a series can be checked on Laurent polynomials. -/
theorem induction {P : Wiener E → Prop} (hP : IsClosed {x | P x}) (h : ∀ f, P (toWiener E f))
    (x : Wiener E) : P x := Completion.induction_on x hP h

/-- A closed property of two series can be checked on Laurent polynomials. -/
theorem induction₂ {P : Wiener E → Wiener E → Prop} (hP : IsClosed {x : Wiener E × Wiener E |
    P x.1 x.2}) (h : ∀ f g, P (toWiener E f) (toWiener E g)) (x y : Wiener E) : P x y :=
  Completion.induction_on₂ x y hP h

section Trunc

theorem continuous_truncPoly (S : Set ℤ) : Continuous (truncPoly (E := E) S) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f ↦ by rw [one_mul]; exact norm_truncPoly_le S f

/-- The part of a series with exponents in `S`. -/
noncomputable def trunc (S : Set ℤ) : Wiener E →+ Wiener E :=
  (truncPoly S).completion (continuous_truncPoly S)

theorem continuous_trunc (S : Set ℤ) : Continuous (trunc (E := E) S) :=
  AddMonoidHom.continuous_completion _ _

@[simp]
theorem trunc_toWiener (S : Set ℤ) (f : E[T;T⁻¹]) :
    trunc S (toWiener E f) = toWiener E (truncPoly S f) := AddMonoidHom.completion_coe _ _ _

theorem norm_trunc_le (S : Set ℤ) (x : Wiener E) : ‖trunc S x‖ ≤ ‖x‖ := by
  induction x using induction with
  | hP => exact isClosed_le (continuous_trunc S).norm continuous_norm
  | h f => rw [trunc_toWiener, norm_toWiener, norm_toWiener]; exact norm_truncPoly_le S f

theorem trunc_trunc (S S' : Set ℤ) (x : Wiener E) : trunc S (trunc S' x) = trunc (S ∩ S') x := by
  induction x using induction with
  | hP => exact isClosed_eq ((continuous_trunc S).comp (continuous_trunc S')) (continuous_trunc _)
  | h f => simp only [trunc_toWiener, truncPoly_truncPoly]

theorem trunc_mul {S S' S'' : Set ℤ} (h : ∀ a ∈ S, ∀ b ∈ S', a + b ∈ S'') (x y : Wiener E) :
    trunc S'' (trunc S x * trunc S' y) = trunc S x * trunc S' y := by
  induction x, y using induction₂ with
  | hP =>
    have hc : Continuous fun x : Wiener E × Wiener E ↦ trunc S x.1 * trunc S' x.2 :=
      ((continuous_trunc S).comp continuous_fst).mul ((continuous_trunc S').comp continuous_snd)
    exact isClosed_eq ((continuous_trunc S'').comp hc) hc
  | h f g => simp only [trunc_toWiener, ← map_mul, truncPoly_mul h]

theorem trunc_add_trunc_compl (S : Set ℤ) (x : Wiener E) : trunc S x + trunc Sᶜ x = x := by
  induction x using induction with
  | hP => exact isClosed_eq ((continuous_trunc S).add (continuous_trunc _)) continuous_id
  | h f =>
    classical
    rw [trunc_toWiener, trunc_toWiener, ← map_add]
    congr 1
    ext n
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_truncPoly, Set.mem_compl_iff]
    split_ifs <;> simp

theorem trunc_eq_self_of_subset {S S' : Set ℤ} (h : S ⊆ S') {x : Wiener E} (hx : trunc S x = x) :
    trunc S' x = x := by
  rw [← hx, trunc_trunc, Set.inter_eq_right.2 h]

/-- The coefficient of `zⁿ` in a series, for complete `E`. -/
noncomputable def coeff (n : ℤ) : Wiener E → E :=
  Completion.extension fun f : E[T;T⁻¹] ↦ f.coeff n

theorem uniformContinuous_laurentCoeff (n : ℤ) :
    UniformContinuous fun f : E[T;T⁻¹] ↦ f.coeff n :=
  let φ : E[T;T⁻¹] →+ E :=
    { toFun := fun f ↦ f.coeff n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  AddMonoidHomClass.uniformContinuous_of_bound φ 1 fun f ↦ by
    rw [one_mul]; exact norm_coeff_le f n

/-- For complete `E`, truncation to finitely many exponents gives a Laurent polynomial. -/
theorem exists_toWiener_eq_trunc [CompleteSpace E] {S : Set ℤ} (hS : S.Finite) (x : Wiener E) :
    ∃ f : E[T;T⁻¹], toWiener E f = trunc S x := by
  classical
  refine ⟨∑ n ∈ hS.toFinset, .single n (coeff n x), ?_⟩
  induction x using induction with
  | hP =>
    refine isClosed_eq ?_ (continuous_trunc S)
    simp only [map_sum]
    refine continuous_finsetSum _ fun n _ ↦ ?_
    exact continuous_toWiener.comp
      ((continuous_laurent_single n).comp Completion.continuous_extension)
  | h f =>
    rw [trunc_toWiener]
    congr 1
    have hc : ∀ n, coeff n (toWiener E f) = f.coeff n := fun n ↦
      Completion.extension_coe (uniformContinuous_laurentCoeff n) f
    ext m
    rw [coeff_truncPoly, AddMonoidAlgebra.coeff_sum, sum_apply]
    simp only [hc, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    simp

end Trunc

section Subrings

/-- The series with exponents in an additive submonoid of `ℤ` form a subring. -/
noncomputable def supported (S : AddSubmonoid ℤ) : Subring (Wiener E) where
  __ := (trunc (S : Set ℤ)).eqLocus (.id (Wiener E))
  mul_mem' {x y} hx hy := by
    have hx' : trunc (S : Set ℤ) x = x := hx
    have hy' : trunc (S : Set ℤ) y = y := hy
    have h := trunc_mul (S := (S : Set ℤ)) (S' := S) (S'' := S)
      (fun a ha b hb ↦ S.add_mem ha hb) x y
    rwa [hx', hy'] at h
  one_mem' := by
    change trunc (S : Set ℤ) (1 : Wiener E) = 1
    rw [← map_one (toWiener E), trunc_toWiener, truncPoly_eq_self.2]
    intro n hn
    have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ S.zero_mem)
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right hn0]

theorem mem_supported {S : AddSubmonoid ℤ} {x : Wiener E} :
    x ∈ supported S ↔ trunc (S : Set ℤ) x = x := Iff.rfl

theorem isClosed_supported (S : AddSubmonoid ℤ) :
    IsClosed ((supported S : Subring (Wiener E)) : Set (Wiener E)) :=
  isClosed_eq (continuous_trunc _) continuous_id

theorem trunc_mem_supported (S : AddSubmonoid ℤ) {S' : Set ℤ} (h : S' ⊆ S) (x : Wiener E) :
    trunc S' x ∈ supported S := by
  rw [mem_supported, trunc_trunc, Set.inter_eq_right.2 h]

instance (S : AddSubmonoid ℤ) : CompleteSpace (supported (E := E) S) :=
  (isClosed_supported S).completeSpace_coe

/-- The nonnegative exponents. -/
def nonnegExponents : AddSubmonoid ℤ where
  carrier := Set.Ici 0
  add_mem' ha hb := Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 ha) (Set.mem_Ici.1 hb))
  zero_mem' := Set.mem_Ici.2 le_rfl

/-- The nonpositive exponents. -/
def nonposExponents : AddSubmonoid ℤ where
  carrier := Set.Iic 0
  add_mem' ha hb := Set.mem_Iic.2 (add_nonpos (Set.mem_Iic.1 ha) (Set.mem_Iic.1 hb))
  zero_mem' := Set.mem_Iic.2 le_rfl

variable (E) in
/-- The series in nonnegative powers of `z`. -/
noncomputable abbrev nonneg : Subring (Wiener E) := supported nonnegExponents

variable (E) in
/-- The series in nonpositive powers of `z`. -/
noncomputable abbrev nonpos : Subring (Wiener E) := supported nonposExponents

theorem mem_nonneg {x : Wiener E} : x ∈ nonneg E ↔ trunc (Set.Ici 0) x = x := Iff.rfl

theorem mem_nonpos {x : Wiener E} : x ∈ nonpos E ↔ trunc (Set.Iic 0) x = x := Iff.rfl

variable (E) in
/-- The series with finitely many negative powers of `z`. -/
noncomputable def bddBelow : Subring (Wiener E) where
  carrier := {x | ∃ k : ℤ, trunc (Set.Ici k) x = x}
  mul_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    have h := trunc_mul (S := Set.Ici k) (S' := Set.Ici l) (S'' := Set.Ici (k + l))
      (fun a ha b hb ↦ Set.mem_Ici.2 (add_le_add (Set.mem_Ici.1 ha) (Set.mem_Ici.1 hb))) x y
    rwa [hk, hl] at h
  one_mem' := ⟨0, mem_nonneg.1 (nonneg E).one_mem⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨min k l, ?_⟩
    rw [map_add, trunc_eq_self_of_subset (Set.Ici_subset_Ici.2 (min_le_left k l)) hk,
      trunc_eq_self_of_subset (Set.Ici_subset_Ici.2 (min_le_right k l)) hl]
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' {x} hx := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [map_neg, hk]⟩

theorem nonneg_le_bddBelow : nonneg E ≤ bddBelow E := fun _ hx ↦ ⟨0, mem_nonneg.1 hx⟩

theorem toWiener_mem_bddBelow (f : E[T;T⁻¹]) : toWiener E f ∈ bddBelow E := by
  obtain ⟨k, hk⟩ := f.coeff.support.bddBelow
  refine ⟨k, ?_⟩
  rw [trunc_toWiener, truncPoly_eq_self.2]
  intro n hn
  by_contra h
  exact hn (hk (Finsupp.mem_support_iff.2 h))

theorem toWiener_posInclusion_mem (p : E[X]) : toWiener E (posInclusion E p) ∈ nonneg E := by
  rw [mem_nonneg, trunc_toWiener, truncPoly_eq_self.2]
  exact fun n hn ↦ coeff_posInclusion_of_neg p (not_le.1 (mt Set.mem_Ici.2 hn))

theorem toWiener_negInclusion_mem (p : E[X]) : toWiener E (negInclusion E p) ∈ nonpos E := by
  rw [mem_nonpos, trunc_toWiener, truncPoly_eq_self.2]
  intro n hn
  have hn' : 0 < n := not_le.1 (mt Set.mem_Iic.2 hn)
  rw [coeff_negInclusion]
  exact coeff_posInclusion_of_neg p (by omega)

/-- A Laurent polynomial which is a series in nonnegative powers lies in `E[z]`. -/
theorem exists_posInclusion_eq_of_mem_nonneg {f : E[T;T⁻¹]} (hf : toWiener E f ∈ nonneg E) :
    ∃ p : E[X], posInclusion E p = f := by
  rw [mem_nonneg, trunc_toWiener] at hf
  have h := truncPoly_eq_self.1 (toWiener_injective hf)
  exact exists_posInclusion_eq f fun n hn ↦ h n (mt Set.mem_Ici.1 (not_le.2 hn))

/-- For complete `E`, a series in nonpositive powers with finitely many terms lies in `E[z⁻¹]`. -/
theorem exists_toWiener_negInclusion_eq [CompleteSpace E] {x : Wiener E} (hx : x ∈ nonpos E)
    (hx' : x ∈ bddBelow E) : ∃ p : E[X], toWiener E (negInclusion E p) = x := by
  obtain ⟨k, hk⟩ := hx'
  have hfin : trunc (Set.Icc k 0) x = x := by
    have h : trunc (Set.Ici k) (trunc (Set.Iic 0) x) = x := by
      rw [mem_nonpos.1 hx, hk]
    rwa [trunc_trunc, Set.Ici_inter_Iic] at h
  obtain ⟨f, hf⟩ := exists_toWiener_eq_trunc (Set.finite_Icc k 0) x
  rw [hfin] at hf
  subst hf
  rw [mem_nonpos, trunc_toWiener] at hx
  have h := truncPoly_eq_self.1 (toWiener_injective hx)
  obtain ⟨p, hp⟩ := exists_negInclusion_eq f fun n hn ↦
    h n (mt Set.mem_Iic.1 (not_le.2 hn))
  exact ⟨p, by rw [hp]⟩

end Subrings

section Map

variable {F G : Type*} [NormedRing F] [NormedRing G]

theorem continuous_laurentMap (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous (laurentMap f) :=
  AddMonoidHomClass.continuous_of_bound (laurentMap f) 1 fun x ↦ by
    rw [one_mul]; exact norm_laurentMap_le f hf x

/-- The map of Wiener rings induced by a short ring homomorphism. -/
noncomputable def map (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Wiener E →+* Wiener F :=
  Completion.mapRingHom (laurentMap f) (continuous_laurentMap f hf)

theorem continuous_map (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous (map f hf) :=
  Completion.continuous_map

@[simp]
theorem map_toWiener (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (x : E[T;T⁻¹]) :
    map f hf (toWiener E x) = toWiener F (laurentMap f x) := Completion.mapRingHom_coe _ _

theorem norm_map_le (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (x : Wiener E) :
    ‖map f hf x‖ ≤ ‖x‖ := by
  induction x using induction with
  | hP => exact isClosed_le (continuous_map f hf).norm continuous_norm
  | h x => rw [map_toWiener, norm_toWiener, norm_toWiener]; exact norm_laurentMap_le f hf x

theorem map_map (g : F →+* G) (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (h : E →+* G) (hh : ∀ x, ‖h x‖ ≤ ‖x‖) (hgf : ∀ x, g (f x) = h x) (x : Wiener E) :
    map g hg (map f hf x) = map h hh x := by
  induction x using induction with
  | hP =>
    exact isClosed_eq ((continuous_map g hg).comp (continuous_map f hf)) (continuous_map h hh)
  | h x =>
    rw [map_toWiener, map_toWiener, map_toWiener]
    congr 1
    ext n
    simp [hgf]

theorem map_trunc (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (S : Set ℤ) (x : Wiener E) :
    map f hf (trunc S x) = trunc S (map f hf x) := by
  induction x using induction with
  | hP =>
    exact isClosed_eq ((continuous_map f hf).comp (continuous_trunc S))
      ((continuous_trunc S).comp (continuous_map f hf))
  | h x => rw [trunc_toWiener, map_toWiener, map_toWiener, trunc_toWiener, laurentMap_truncPoly]

theorem map_mem_supported (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (S : AddSubmonoid ℤ)
    {x : Wiener E} (hx : x ∈ supported S) : map f hf x ∈ supported S := by
  rw [mem_supported] at hx ⊢
  rw [← map_trunc, hx]

/-- The map between rings of series with exponents in `S` induced by a short ring homomorphism. -/
noncomputable def mapSupported (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (S : AddSubmonoid ℤ) :
    supported (E := E) S →+* supported (E := F) S :=
  (map f hf).restrict _ _ fun _ hx ↦ map_mem_supported f hf S hx

@[simp]
theorem coe_mapSupported (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (S : AddSubmonoid ℤ)
    (x : supported (E := E) S) : (mapSupported f hf S x : Wiener F) = map f hf x := rfl

end Map

end Wiener

end BanachK
