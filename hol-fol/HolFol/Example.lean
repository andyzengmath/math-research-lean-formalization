module

public import HolFol.Concentrated
public import HolFol.Independence
public import HolFol.Vertices
public import Mathlib.Algebra.MvPolynomial.PDeriv
import HolFol.Components
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination

/-!
# A singular example: the vector fields `(x, y) ∂ₓ` on the plane

This is the polynomial form of Example `ex:xy` of the paper. It shows that the hypotheses of the
main theorems hold for a module of vector fields which is not projective, it gives an explicit
structure on the resolution, and it shows that this structure is not unique and that comparisons
between two structures need not be strict.

Let `A = k[x, y]`, where `k` is a commutative ring. We regard `A` as a dg algebra which is
concentrated in degree zero. The module `(x, y) ∂ₓ` of vector fields is closed under the bracket. We
identify it with the ideal `(x, y)`, so that `f` stands for the vector field `f ∂ₓ`. Its Koszul
resolution is the complex `A → A²`, `h ↦ (-y h, x h)`, in the degrees `-1` and `0`, with the
augmentation `(a, b) ↦ a x + b y`.

The formulas are those of the paper, but the ring is different. The paper uses the sheaf of
holomorphic functions on `ℂ²` and then passes to the Dolbeault complex. Here the coefficients are
polynomials and there are no differential forms, so the differential of the dg algebra is zero. The
statement that comparisons need not be strict uses that the coefficients are polynomials, see
`HolFol.exists_xy_comparison`.

## The general constructions

* `HolFol.DGModule.twoTerm`: a linear map `X → Y` as a dg module in the degrees `-1` and `0`;
* `HolFol.AdaptedResolution.ofExact`: an exact sequence `0 → X → Y → L → 0`, where `X` and `Y` are
  projective, is an adapted resolution of length one;
* `HolFol.DGLieAlgebroid.ofDerivation`: the dg Lie algebroid of the vector fields `f D`, where `D`
  is a fixed derivation and `f` lies in an ideal.

## The example

* `HolFol.xyResolution`, `HolFol.xyAlgebroid`: the resolution and the dg Lie algebroid of the
  example;
* `HolFol.exists_xy_transfer`: the transfer theorem for the example;
* `HolFol.not_projective_xyIdeal`: the module `(x, y)` is not projective;
* `HolFol.xyModel`, `HolFol.xyModel_zero_formulas`: the explicit dg Lie algebroid of the paper on
  the Koszul complex, as the member `c = 0` of a family with a parameter `c` in `A`, and its
  formulas;
* `HolFol.exists_xyModel_transfer`: the resolution is a strict morphism from the `L∞`-algebroid of
  the explicit model, which has no brackets with more than two inputs;
* `HolFol.exists_xy_comparison`: there are comparisons between the structures for `c = 0` and
  `c = 1`, and the second Taylor coefficient of each of them is not zero;
* `HolFol.isContractibleKan_xy_structures`, `HolFol.infinite_xy_structures`: the space of structures
  is a contractible Kan complex with infinitely many vertices.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section Constructions

variable (k : Type*) {A X Y : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable [AddCommGroup X] [Module k X] [Module A X] [AddCommGroup Y] [Module k Y] [Module A Y]
variable [IsScalarTower k A X] [IsScalarTower k A Y]

/-- A linear map `f : X → Y` as a dg module with `X` in degree `-1` and `Y` in degree `0`. -/
noncomputable def DGModule.twoTerm (f : X →ₗ[A] Y) : DGModule (Cdga.ofComm k A) (X × Y) where
  gr := twoTermGr k X Y
  smul_mem {i j a u} ha hu := by
    rcases mem_concGr.1 ha with rfl | rfl
    · obtain ⟨h₁, h₂⟩ := mem_twoTermGr.1 hu
      rw [zero_add]
      exact mem_twoTermGr.2 ⟨h₁.imp_right fun h ↦ by simp [h], h₂.imp_right fun h ↦ by simp [h]⟩
    · rw [zero_smul]
      exact zero_mem _
  d := LinearMap.inr k X Y ∘ₗ f.restrictScalars k ∘ₗ LinearMap.fst k X Y
  d_mem {i u} hu := mem_twoTermGr.2 ⟨.inr rfl, (mem_twoTermGr.1 hu).1.imp (by lia)
    fun h ↦ by simp [h]⟩
  d_smul {i a} ha u := by
    rcases mem_concGr.1 ha with rfl | rfl
    · simp [Cdga.ofComm]
    · simp
  d_d _ := by simp

@[simp]
theorem DGModule.twoTerm_d (f : X →ₗ[A] Y) (u : X × Y) :
    (DGModule.twoTerm k f).d u = (0, f u.1) := rfl

variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]

omit [Module k X] [IsScalarTower k A X] in
/-- For `𝓐 = A₀` the module `A ⊗ X` is `X`. -/
theorem bijective_extMap_id :
    Function.Bijective (extMap (A := A) (LinearMap.id : X →ₗ[A] X)) := by
  have h : extMap (A := A) (LinearMap.id : X →ₗ[A] X) = (TensorProduct.lid A X).toLinearMap :=
    TensorProduct.ext' fun a x ↦ by simp
  rw [h]
  exact (TensorProduct.lid A X).bijective

/-- An exact sequence `0 → X → Y → L → 0`, where `X` and `Y` are projective, is an adapted
resolution of `L` of length one over the dg algebra `A` in degree zero. -/
noncomputable def AdaptedResolution.ofExact [Module.Projective A X] [Module.Projective A Y]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] L) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    AdaptedResolution A (X × Y) L 0 (DGModule.twoTerm k f) (DGModule.ofModule k A L) where
  r := 1
  gr := twoTermGr A X Y
  gr_eq_bot i hi := by
    refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
    obtain ⟨h₁, h₂⟩ := mem_twoTermGr.1 hu
    exact Prod.ext (h₁.resolve_left (by push_cast at hi; lia))
      (h₂.resolve_left (by push_cast at hi; lia))
  projective := projective_gr_of_projective _
  incV := LinearMap.id
  incV_mem hv := mem_twoTermGr.2 (mem_twoTermGr.1 hv)
  bijective_incV := bijective_extMap_id
  incL := LinearMap.id
  incL_mem _ := mem_concGr.2 (.inl rfl)
  bijective_incL := bijective_extMap_id
  d₀ := LinearMap.inr A X Y ∘ₗ f ∘ₗ LinearMap.fst A X Y
  d₀_mem {i u} hu := mem_twoTermGr.2 ⟨.inr rfl, (mem_twoTermGr.1 hu).1.imp (by lia)
    fun h ↦ by simp [h]⟩
  d_incV v := by
    rw [show (DGModule.twoTerm k f).d (LinearMap.id v) - LinearMap.id
      ((LinearMap.inr A X Y ∘ₗ f ∘ₗ LinearMap.fst A X Y) v) = 0 from sub_self _]
    exact zero_mem _
  p₀ := g ∘ₗ LinearMap.snd A X Y
  p₀_eq_zero hi hv := by simp [(mem_twoTermGr.1 hv).2.resolve_left hi]
  p₀_surjective l := (hg l).imp' (fun y ↦ (0, y)) fun _ h ↦ h
  p₀_d₀ v := hfg.apply_apply_eq_zero v.1
  exact_p₀ v hv h := by
    obtain ⟨x, hx⟩ := (hfg v.2).1 h
    exact ⟨(x, 0), mem_twoTermGr.2 ⟨.inl rfl, .inr rfl⟩,
      Prod.ext ((mem_twoTermGr.1 hv).1.resolve_left (by lia)).symm hx⟩
  d₀_d₀ _ := by simp
  exact_d₀ i hi v hv h := by
    have h₁ : v.1 = 0 := hf (by simpa using h)
    have h₂ : v.2 = 0 := (mem_twoTermGr.1 hv).2.resolve_left hi.ne
    exact ⟨0, zero_mem _, (map_zero _).trans (Prod.ext h₁ h₂).symm⟩
  p := g ∘ₗ LinearMap.snd A X Y
  p_incV _ := rfl
  p_d v := hfg.apply_apply_eq_zero v.1

variable {k}

/-- **The vector fields `f D` with coefficients in an ideal.** Let `D` be a derivation of `A` and
`I` an ideal. The vector fields `f D` with `f ∈ I` form a Lie algebroid over `A`: an element `f` of
`I` stands for `f D`, the bracket is `[f, g] = f D g - g D f`, and the anchor of `f` is `f D`. -/
noncomputable def DGLieAlgebroid.ofDerivation (D : Derivation k A A) (I : Ideal A) :
    DGLieAlgebroid (DGModule.ofModule k A I) where
  bracket := LinearMap.mk₂ k
    (fun f g ↦ ⟨f * D g - g * D f, sub_mem (I.mul_mem_right _ f.2) (I.mul_mem_right _ g.2)⟩)
    (fun f f' g ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add]; ring)
    (fun c f g ↦ Subtype.ext <| by simp [smul_sub])
    (fun f g g' ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add]; ring)
    (fun c f g ↦ Subtype.ext <| by simp [smul_sub])
  anchor := LinearMap.mk₂ k (fun f a ↦ f * D a) (fun f f' a ↦ by simp [add_mul])
    (fun c f a ↦ by simp) (fun f a a' ↦ by simp [mul_add]) (fun c f a ↦ by simp)
  bracket_mem {i j f g} hf hg := by
    rcases mem_concGr.1 hf with rfl | rfl
    · rcases mem_concGr.1 hg with rfl | rfl
      · exact mem_concGr.2 (.inl rfl)
      · rw [map_zero]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
  anchor_mem {i j f a} hf ha := by
    rcases mem_concGr.1 hf with rfl | rfl
    · rcases mem_concGr.1 ha with rfl | rfl
      · exact mem_concGr.2 (.inl rfl)
      · rw [map_zero]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
  bracket_skew {i j f g} hf hg := by
    rcases mem_concGr.1 hf with rfl | rfl
    · refine Subtype.ext ?_
      simp
    · simp
  jacobi {i j f g} hf hg h := by
    rcases mem_concGr.1 hf with rfl | rfl
    · refine Subtype.ext ?_
      simp only [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.mk₂_apply, Submodule.coe_add,
        map_sub, D.leibniz, smul_eq_mul]
      ring
    · simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  d_bracket _ _ := by
    simp only [DGModule.ofModule, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  anchor_mul {i j f a} hf ha b := by
    rcases mem_concGr.1 hf with rfl | rfl
    · simp only [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.mk₂_apply, D.leibniz,
        smul_eq_mul]
      ring
    · simp
  anchor_smul a f b := by simp [mul_assoc]
  anchor_bracket {i j f g} hf hg a := by
    rcases mem_concGr.1 hf with rfl | rfl
    · simp only [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.mk₂_apply, D.leibniz,
        smul_eq_mul]
      ring
    · simp
  anchor_d _ _ := by simp [DGModule.ofModule, Cdga.ofComm]
  leibniz {i j f a} hf ha g := by
    rcases mem_concGr.1 hf with rfl | rfl
    · refine Subtype.ext ?_
      simp only [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.mk₂_apply, Submodule.coe_add,
        Submodule.coe_smul, D.leibniz, smul_eq_mul]
      ring
    · simp

theorem DGLieAlgebroid.coe_ofDerivation_bracket (D : Derivation k A A) (I : Ideal A) (f g : I) :
    ((DGLieAlgebroid.ofDerivation D I).bracket f g : A) = f * D g - g * D f := rfl

theorem DGLieAlgebroid.ofDerivation_anchor (D : Derivation k A A) (I : Ideal A) (f : I) (a : A) :
    (DGLieAlgebroid.ofDerivation D I).anchor f a = f * D a := rfl

end Constructions

section Plane

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- The polynomial ring `k[x, y]`, with `x = X 0` and `y = X 1`. -/
abbrev PlaneAlg : Type _ := MvPolynomial (Fin 2) k

/-- The ideal `(x, y)`. An element `f` stands for the vector field `f ∂ₓ`. -/
noncomputable def xyIdeal : Ideal (PlaneAlg k) := Ideal.span {X 0, X 1}

variable {k} in
theorem mem_xyIdeal {f : PlaneAlg k} : f ∈ xyIdeal k ↔ ∃ a b, a * X 0 + b * X 1 = f :=
  Ideal.mem_span_pair

/-- The Koszul differential `h ↦ (-y h, x h)`. -/
noncomputable def xyKoszul : PlaneAlg k →ₗ[PlaneAlg k] PlaneAlg k × PlaneAlg k :=
  LinearMap.toSpanSingleton (PlaneAlg k) (PlaneAlg k × PlaneAlg k) (-X 1, X 0)

/-- The augmentation `(a, b) ↦ a x + b y`. -/
noncomputable def xyAug : PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k] xyIdeal k :=
  ((LinearMap.toSpanSingleton (PlaneAlg k) (PlaneAlg k) (X 0)).coprod
    (LinearMap.toSpanSingleton (PlaneAlg k) (PlaneAlg k) (X 1))).codRestrict (xyIdeal k)
      fun u ↦ mem_xyIdeal.2 ⟨u.1, u.2, rfl⟩

variable {k}

theorem xyKoszul_apply (h : PlaneAlg k) : xyKoszul k h = (-(X 1 * h), X 0 * h) := by
  simp [xyKoszul, mul_comm]

theorem coe_xyAug (u : PlaneAlg k × PlaneAlg k) :
    (xyAug k u : PlaneAlg k) = u.1 * X 0 + u.2 * X 1 := rfl

/-- The elements `x`, `y` form a regular sequence: the relations between them are multiples of the
relation `x y = y x`. -/
theorem exists_of_mul_X_eq {a b : PlaneAlg k} (h : a * X 0 = b * X 1) :
    ∃ c, a = c * X 1 ∧ b = c * X 0 := by
  obtain ⟨c, rfl⟩ : X 0 ∣ b := by
    rw [X_dvd_iff_modMonomial_eq_zero]
    ext m
    by_cases hm : Finsupp.single 0 1 ≤ m
    · exact coeff_modMonomial_of_le _ hm
    · rw [coeff_modMonomial_of_not_le _ hm, ← coeff_mul_X m 1 b, ← h, coeff_mul_X',
        ite_eq_right]
      · rfl
      · simpa [Finsupp.single_le_iff] using hm
  refine ⟨c, (isRegular_X (R := k) (n := (0 : Fin 2))).right ?_, mul_comm _ _⟩
  simp only [h]
  ring

theorem xyKoszul_injective : Function.Injective (xyKoszul k) := fun a b h ↦ by
  rw [xyKoszul_apply, xyKoszul_apply] at h
  exact (isRegular_X (R := k) (n := (0 : Fin 2))).left (Prod.ext_iff.1 h).2

/-- The Koszul complex of `x`, `y` is exact. -/
theorem exact_xyKoszul_xyAug : Function.Exact (xyKoszul k) (xyAug k) := fun u ↦ by
  constructor
  · intro h
    have h' : -u.1 * X 0 = u.2 * X 1 := by
      have := congr_arg Subtype.val h
      rw [coe_xyAug, ZeroMemClass.coe_zero] at this
      linear_combination -this
    obtain ⟨c, h₁, h₂⟩ := exists_of_mul_X_eq h'
    refine ⟨c, (xyKoszul_apply c).trans (Prod.ext ?_ ?_)⟩
    · change -(X 1 * c) = u.1
      linear_combination h₁
    · change X 0 * c = u.2
      linear_combination -h₂
  · rintro ⟨h, rfl⟩
    refine Subtype.ext ?_
    rw [coe_xyAug, xyKoszul_apply, ZeroMemClass.coe_zero]
    ring

theorem xyAug_surjective : Function.Surjective (xyAug k) := fun ⟨f, hf⟩ ↦ by
  obtain ⟨a, b, h⟩ := mem_xyIdeal.1 hf
  exact ⟨(a, b), Subtype.ext h⟩

variable (k)

/-- The underlying module `A × A²` of the Koszul complex, with elements `(h, a, b)`. -/
abbrev XYModule : Type _ := PlaneAlg k × PlaneAlg k × PlaneAlg k

/-- The Koszul complex `A → A²` as a dg module in the degrees `-1` and `0`. -/
noncomputable abbrev xyComplex : DGModule (Cdga.ofComm k (PlaneAlg k)) (XYModule k) :=
  DGModule.twoTerm k (xyKoszul k)

/-- **The Koszul resolution of `(x, y)`**, as an adapted resolution of length one. -/
noncomputable def xyResolution :
    AdaptedResolution (PlaneAlg k) (XYModule k) (xyIdeal k) 0 (xyComplex k)
      (DGModule.ofModule k (PlaneAlg k) (xyIdeal k)) :=
  .ofExact k (xyKoszul k) (xyAug k) xyKoszul_injective exact_xyKoszul_xyAug xyAug_surjective

variable {k} in
/-- The map of the resolution is `(h, a, b) ↦ a x + b y`. -/
theorem coe_xyResolution_p (u : XYModule k) :
    ((xyResolution k).p u : PlaneAlg k) = u.2.1 * X 0 + u.2.2 * X 1 := rfl

/-- **The Lie algebroid of the vector fields `(x, y) ∂ₓ`**, as a dg Lie algebroid in degree
zero. -/
noncomputable def xyAlgebroid : DGLieAlgebroid (DGModule.ofModule k (PlaneAlg k) (xyIdeal k)) :=
  .ofDerivation (pderiv 0) (xyIdeal k)

variable {k}

/-- The bracket is the commutator of vector fields: `[f ∂ₓ, g ∂ₓ] = (f ∂ₓ g - g ∂ₓ f) ∂ₓ`. -/
theorem coe_xyAlgebroid_bracket (f g : xyIdeal k) :
    ((xyAlgebroid k).bracket f g : PlaneAlg k) =
      f * pderiv 0 (g : PlaneAlg k) - g * pderiv 0 (f : PlaneAlg k) := rfl

/-- The anchor of `f` is the vector field `f ∂ₓ`. -/
theorem xyAlgebroid_anchor (f : xyIdeal k) (a : PlaneAlg k) :
    (xyAlgebroid k).anchor f a = f * pderiv 0 a := rfl

/-- The anchor is injective, so that `(x, y)` is a module of vector fields. -/
theorem xyAlgebroid_anchor_injective : Function.Injective (xyAlgebroid k).anchor := fun f g h ↦ by
  have := LinearMap.congr_fun h (X 0)
  rw [xyAlgebroid_anchor, xyAlgebroid_anchor, pderiv_X_self, mul_one, mul_one] at this
  exact Subtype.ext this

/-- **Adapted transfer for the vector fields `(x, y) ∂ₓ`** (Example `ex:xy`). On the Koszul
resolution there is an `L∞`-algebroid, given by its shifted brackets `s.q` and anchors `s.Q`, such
that

* the unary bracket is the Koszul differential;
* the anchor of `u = (h, a, b)` is the vector field `(a x + b y) ∂ₓ`, and there are no higher
  anchors;
* the resolution maps the binary bracket to the commutator of vector fields;
* the brackets with more than three inputs are zero.

It is not trivial. The resolution maps `e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)` to `x ∂ₓ` and `y ∂ₓ`.
The anchor of `e₁` and the bracket of `e₁` and `e₂` are not zero. -/
theorem exists_xy_transfer [Algebra ℚ k] [Nontrivial k] :
    ∃ s : LInfAlgebroid (xyComplex k).shift.toGrModule,
      (∀ u, s.q (ι _ (shift _ _ u)) = -shift _ _ ((xyComplex k).d u)) ∧
      (∀ u a, s.Q a (ι _ (shift _ _ u)) = (u.2.1 * X 0 + u.2.2 * X 1) * pderiv 0 a) ∧
      s.StrictAnchor ∧
      (∀ u v,
        (xyResolution k).p ((shift _ _).symm (s.q (ι _ (shift _ _ u) * ι _ (shift _ _ v)))) =
          (xyAlgebroid k).bracket ((xyResolution k).p u) ((xyResolution k).p v)) ∧
      (∀ n > 3, ∀ c ∈ ar (xyComplex k).shift.gr n, s.q c = 0) ∧
      s.Q (X 0) (ι _ (shift _ _ (0, 1, 0))) ≠ 0 ∧
      s.q (ι _ (shift _ _ (0, 1, 0)) * ι _ (shift _ _ (0, 0, 1))) ≠ 0 := by
  obtain ⟨s, h₁, h₂, h₃, h₄, -, h₅⟩ := exists_adapted_transfer
    (Cdga.isFormAlgebra_ofComm k (PlaneAlg k)) (xyAlgebroid k) (xyResolution k)
  have hQ (u : XYModule k) (a : PlaneAlg k) :
      s.Q a (ι _ (shift _ _ u)) = (u.2.1 * X 0 + u.2.2 * X 1) * pderiv 0 a := by
    induction u using Decomposition.inductionOn (xyComplex k).gr with
    | zero => simp
    | @homogeneous i u =>
      rw [h₂ i 0 u u.2 a (Cdga.mem_ofComm_gr.2 (.inl rfl)), zero_mul, Int.negOnePow_zero, one_smul]
      rfl
    | add u v hu hv =>
      simp only [map_add, hu, hv, Prod.snd_add, Prod.fst_add]
      ring
  have hq (u v : XYModule k) :
      (xyResolution k).p ((shift _ _).symm (s.q (ι _ (shift _ _ u) * ι _ (shift _ _ v)))) =
        (xyAlgebroid k).bracket ((xyResolution k).p u) ((xyResolution k).p v) := by
    induction u using Decomposition.inductionOn (xyComplex k).gr with
    | zero => simp
    | @homogeneous i u =>
      rw [h₄ i u u.2 v]
      rcases (mem_twoTermGr.1 u.2).2 with rfl | hu
      · rw [Int.negOnePow_zero, one_smul]
      · have hp : (xyResolution k).p u = 0 := (congr_arg (xyAug k) hu).trans (map_zero _)
        rw [hp, map_zero, LinearMap.zero_apply, smul_zero]
    | add u u' hu hu' => simp only [map_add, add_mul, LinearMap.add_apply, hu, hu']
  refine ⟨s, h₁, hQ, h₃, hq, h₅, ?_, fun h ↦ ?_⟩
  · rw [hQ]
    simp
  · have := congr_arg Subtype.val (hq (0, 1, 0) (0, 0, 1))
    rw [h, map_zero, map_zero, coe_xyAlgebroid_bracket, coe_xyResolution_p,
      coe_xyResolution_p] at this
    simp at this

/-- The module `(x, y)` is not projective, and in particular not free. So the example is singular:
the vector fields `(x, y) ∂ₓ` are not the sections of a vector bundle. -/
theorem not_projective_xyIdeal [Nontrivial k] : ¬ Module.Projective (PlaneAlg k) (xyIdeal k) := by
  intro _
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (xyAug k) LinearMap.id xyAug_surjective
  let x : xyIdeal k := ⟨X 0, mem_xyIdeal.2 ⟨1, 0, by simp⟩⟩
  let y : xyIdeal k := ⟨X 1, mem_xyIdeal.2 ⟨0, 1, by simp⟩⟩
  have hxy : (X 1 : PlaneAlg k) • σ x = (X 0 : PlaneAlg k) • σ y := by
    rw [← map_smul, ← map_smul]
    exact congr_arg σ (Subtype.ext (mul_comm _ _))
  have h₁ : (σ y).1 * X 0 = (σ x).1 * X 1 := by
    have := (Prod.ext_iff.1 hxy).1
    simp only [Prod.smul_fst, smul_eq_mul] at this
    linear_combination -this
  have h₂ : (σ y).2 * X 0 = (σ x).2 * X 1 := by
    have := (Prod.ext_iff.1 hxy).2
    simp only [Prod.smul_snd, smul_eq_mul] at this
    linear_combination -this
  obtain ⟨a, -, ha⟩ := exists_of_mul_X_eq h₁
  obtain ⟨b, -, hb⟩ := exists_of_mul_X_eq h₂
  have hx : (σ x).1 * X 0 + (σ x).2 * X 1 = X 0 := congr_arg Subtype.val (LinearMap.congr_fun hσ x)
  have h : a * X 0 + b * X 1 = 1 := by
    refine (isRegular_X (R := k) (n := (0 : Fin 2))).right ?_
    simp only [ha, hb] at hx ⊢
    linear_combination hx
  simpa using congr_arg (eval 0) h

end Plane

section Model

/-! ### The explicit model

We write `(h, a, b)` for an element of the Koszul complex, where `h` has degree `-1` and `(a, b)`
has degree zero. -/

open MvPolynomial

variable {k : Type*} [CommRing k]

/-- The bracket of the explicit model, for a parameter `c`. Let `f` and `g` be the coefficients of
the vector fields of `(h, a, b)` and `(h', a', b')`, and let `Δ = a b' - b a'`. The bracket of the
paper is `(f ∂ₓ h' - g ∂ₓ h, f ∂ₓ a' - g ∂ₓ a, f ∂ₓ b' - g ∂ₓ b - Δ)`. We add the multiple `c Δ` of
the relation `(-y, x)` in degree zero and `c (f h' - g h)` in degree `-1`. This does not change the
image of the bracket in the vector fields, since the resolution maps `(-y, x)` to zero. -/
noncomputable def xyBracket (c : PlaneAlg k) : XYModule k →ₗ[k] XYModule k →ₗ[k] XYModule k :=
  .mk₂ k (fun u v ↦
    let f : PlaneAlg k := (xyResolution k).p u
    let g : PlaneAlg k := (xyResolution k).p v
    let Δ := u.2.1 * v.2.2 - u.2.2 * v.2.1
    (f * pderiv 0 v.1 - g * pderiv 0 u.1 + c * (f * v.1 - g * u.1),
      f * pderiv 0 v.2.1 - g * pderiv 0 u.2.1 - c * Δ * X 1,
      f * pderiv 0 v.2.2 - g * pderiv 0 u.2.2 - Δ + c * Δ * X 0))
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring)
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_eq_C_mul] <;> ring)
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring)
    (fun _ _ _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_eq_C_mul] <;> ring)

theorem xyBracket_apply (c h a b h' a' b' : PlaneAlg k) :
    xyBracket c (h, a, b) (h', a', b') =
      ((a * X 0 + b * X 1) * pderiv 0 h' - (a' * X 0 + b' * X 1) * pderiv 0 h +
          c * ((a * X 0 + b * X 1) * h' - (a' * X 0 + b' * X 1) * h),
        (a * X 0 + b * X 1) * pderiv 0 a' - (a' * X 0 + b' * X 1) * pderiv 0 a -
          c * (a * b' - b * a') * X 1,
        (a * X 0 + b * X 1) * pderiv 0 b' - (a' * X 0 + b' * X 1) * pderiv 0 b -
          (a * b' - b * a') + c * (a * b' - b * a') * X 0) := rfl

/-- The bracket of the generators `e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)` is `-e₂ + c r`, where
`r = (0, -y, x)` is the image of `1` under the Koszul differential. For `c = 0` this is the relation
`[e₁, e₂] = -e₂` of the paper. -/
theorem xyBracket_e₁_e₂ (c : PlaneAlg k) :
    xyBracket c (0, 1, 0) (0, 0, 1) = -(0, 0, 1) + c • (0, -X 1, X 0) := by
  simp [xyBracket_apply]

/-- The resolution maps the bracket of the model to the commutator of vector fields. -/
theorem xyResolution_p_xyBracket (c : PlaneAlg k) (u v : XYModule k) :
    (xyResolution k).p (xyBracket c u v) =
      (xyAlgebroid k).bracket ((xyResolution k).p u) ((xyResolution k).p v) := by
  obtain ⟨h, a, b⟩ := u
  obtain ⟨h', a', b'⟩ := v
  refine Subtype.ext ?_
  rw [coe_xyAlgebroid_bracket]
  simp [xyBracket_apply, coe_xyResolution_p]
  ring

theorem mem_xyComplex_zero (a b : PlaneAlg k) : (0, a, b) ∈ (xyComplex k).gr 0 :=
  mem_twoTermGr.2 ⟨.inr rfl, .inl rfl⟩

theorem shift_mem_xyComplex (a b : PlaneAlg k) :
    shift _ _ (0, a, b) ∈ (xyComplex k).shift.gr (-1) :=
  (xyComplex k).shift_mem.2 (mem_twoTermGr.2 ⟨.inr rfl, .inl (neg_add_cancel 1)⟩)

/-- A homogeneous element of the Koszul complex has degree zero or `-1`, or it is zero. -/
theorem xyComplex_cases {i : ℤ} {h a b : PlaneAlg k} (hu : (h, a, b) ∈ (xyComplex k).gr i) :
    i = 0 ∧ h = 0 ∨ i = -1 ∧ a = 0 ∧ b = 0 ∨ h = 0 ∧ a = 0 ∧ b = 0 := by
  have h := mem_twoTermGr.1 hu
  simp only [Prod.mk_eq_zero] at h
  lia

/-- The sign in the identities for two homogeneous elements of the Koszul complex is `1`, unless the
components of degree zero of both elements are zero. -/
private theorem negOnePow_mul_eq_one_or {i j : ℤ} {h a b h' a' b' : PlaneAlg k}
    (hu : (h, a, b) ∈ (xyComplex k).gr i) (hv : (h', a', b') ∈ (xyComplex k).gr j) :
    (i * j).negOnePow = 1 ∨ (a = 0 ∧ b = 0) ∧ a' = 0 ∧ b' = 0 := by
  rcases xyComplex_cases hu with ⟨rfl, -⟩ | ⟨-, hu⟩ | ⟨-, hu⟩
  · exact .inl (by rw [zero_mul, Int.negOnePow_zero])
  all_goals
    rcases xyComplex_cases hv with ⟨rfl, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
    · exact .inl (by rw [mul_zero, Int.negOnePow_zero])
    all_goals exact .inr ⟨hu, hv⟩

/-- **The explicit model of the example.** The bracket `HolFol.xyBracket c` and the anchor
`(h, a, b) ↦ (a x + b y) ∂ₓ` make the Koszul complex a dg Lie algebroid. For `c = 0` it is the one
of Example `ex:xy`, see `HolFol.xyModel_zero_formulas`. The ground ring `k` is any commutative
ring. -/
noncomputable def xyModel (c : PlaneAlg k) : DGLieAlgebroid (xyComplex k) where
  bracket := xyBracket c
  anchor := (xyAlgebroid k).anchor ∘ₗ (xyResolution k).p.restrictScalars k
  bracket_mem {i j u v} hu hv := by
    obtain ⟨h, a, b⟩ := u
    obtain ⟨h', a', b'⟩ := v
    refine mem_twoTermGr.2 ?_
    rcases xyComplex_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases xyComplex_cases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [xyBracket_apply]
  anchor_mem hu ha := (xyAlgebroid k).anchor_mem ((xyResolution k).p_mem _ _ hu) ha
  bracket_skew {i j u v} hu hv := by
    obtain ⟨h, a, b⟩ := u
    obtain ⟨h', a', b'⟩ := v
    rcases negOnePow_mul_eq_one_or hu hv with h | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [h, one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [xyBracket_apply] <;> ring
    · simp [xyBracket_apply]
  jacobi {i j u v} hu hv w := by
    obtain ⟨h, a, b⟩ := u
    obtain ⟨h', a', b'⟩ := v
    obtain ⟨h'', a'', b''⟩ := w
    rcases negOnePow_mul_eq_one_or hu hv with h | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [h, one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [xyBracket_apply] <;> ring
    · simp [xyBracket_apply]
  d_bracket {i u} hu v := by
    obtain ⟨h, a, b⟩ := u
    obtain ⟨h', a', b'⟩ := v
    rcases xyComplex_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [xyBracket_apply, xyKoszul_apply] <;> ring
  anchor_mul hu := (xyAlgebroid k).anchor_mul ((xyResolution k).p_mem _ _ hu)
  anchor_smul r u z := by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul]
    exact (xyAlgebroid k).anchor_smul r _ z
  anchor_bracket hu hv z := by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, xyResolution_p_xyBracket]
    exact (xyAlgebroid k).anchor_bracket ((xyResolution k).p_mem _ _ hu)
      ((xyResolution k).p_mem _ _ hv) z
  anchor_d hu z := by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, (xyResolution k).p_d]
    exact (xyAlgebroid k).anchor_d ((xyResolution k).p_mem _ _ hu) z
  leibniz {i j u r} _ hr v := by
    obtain ⟨h, a, b⟩ := u
    obtain ⟨h', a', b'⟩ := v
    rcases mem_concGr.1 hr with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [xyBracket_apply, xyAlgebroid_anchor, coe_xyResolution_p] <;> ring
    · simp

/-- **The formulas of Example `ex:xy`.** For `e = (a, b)` and `e' = (c, d)` in degree zero let
`f = a x + b y` and `g = c x + d y`. In the notation of the paper the statements are, in this order,
`l₁ h = (-y h, x h)`, `ρ e = f ∂ₓ`,
`l₂ (e, e') = (f ∂ₓ c - g ∂ₓ a, f ∂ₓ d - g ∂ₓ b + b c - a d)`, `l₂ (e, h) = f ∂ₓ h`, the value
`l₂ (h, e) = -l₂ (e, h)` given by graded skew symmetry, and `l₂ (h, h') = 0`. The map `p` of the
paper is given by `HolFol.coe_xyResolution_p`. -/
theorem xyModel_zero_formulas {a b c d f g : PlaneAlg k} (hf : f = a * X 0 + b * X 1)
    (hg : g = c * X 0 + d * X 1) (h h' : PlaneAlg k) :
    (xyComplex k).d (h, 0, 0) = (0, -(X 1 * h), X 0 * h) ∧
    (∀ z, (xyModel 0).anchor (0, a, b) z = f * pderiv 0 z) ∧
    (xyModel 0).bracket (0, a, b) (0, c, d) =
      (0, f * pderiv 0 c - g * pderiv 0 a, f * pderiv 0 d - g * pderiv 0 b + b * c - a * d) ∧
    (xyModel 0).bracket (0, a, b) (h, 0, 0) = (f * pderiv 0 h, 0, 0) ∧
    (xyModel 0).bracket (h, 0, 0) (0, a, b) = (-(f * pderiv 0 h), 0, 0) ∧
    (xyModel 0).bracket (h, 0, 0) (h', 0, 0) = 0 := by
  subst hf hg
  refine ⟨congr_arg (Prod.mk 0) (xyKoszul_apply h), fun z ↦ rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [xyModel, xyBracket_apply]
  ring

/-- The anchor of the model is the anchor of the vector fields, composed with the resolution. -/
theorem xyModel_anchor (c : PlaneAlg k) (u : XYModule k) (z : PlaneAlg k) :
    (xyModel c).anchor u z = (xyAlgebroid k).anchor ((xyResolution k).p u) z := rfl

variable {ℓ : LInfAlgebroid (DGModule.ofModule k (PlaneAlg k) (xyIdeal k)).shift.toGrModule}
variable {s s' : LInfAlgebroid (xyComplex k).shift.toGrModule}

/-- The resolution is a strict morphism from the `L∞`-algebroid of the explicit model to the one of
the vector fields `(x, y) ∂ₓ`. -/
theorem xyModel_isStrictHom {c : PlaneAlg k} (hs : (xyModel c).IsShift s)
    (hℓ : (xyAlgebroid k).IsShift ℓ) :
    IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom _ (xyResolution k).p) :=
  hs.isStrictHom hℓ (xyResolution k).p_mem (xyResolution k).p_d
    (fun _ _ _ _ ↦ xyResolution_p_xyBracket c _ _) (xyModel_anchor c)

/-- **An explicit instance of the transfer theorem.** The `L∞`-algebroid `s` of the explicit model
has all properties in the conclusion of `HolFol.exists_adapted_transfer_strict`: its unary bracket
is the Koszul differential, there are no higher anchors, and the resolution is a strict morphism to
the `L∞`-algebroid `ℓ` of the vector fields `(x, y) ∂ₓ`. The transfer theorem gives a structure
without brackets of more than three inputs. Here the brackets of three inputs are zero, too. This
holds for every commutative ring `k` and every parameter `c`. -/
theorem exists_xyModel_transfer (c : PlaneAlg k) (hℓ : (xyAlgebroid k).IsShift ℓ) :
    ∃ s : LInfAlgebroid (xyComplex k).shift.toGrModule, (xyModel c).IsShift s ∧
      (∀ u, s.q (ι _ u) = (xyComplex k).shift.d u) ∧ s.StrictAnchor ∧
      (∀ n ≥ 3, ∀ w ∈ ar (xyComplex k).shift.gr n, s.q w = 0) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom _ (xyResolution k).p) :=
  let ⟨s, hs⟩ := (xyModel c).exists_isShift
  ⟨s, hs, hs.q_eq_d, hs.strictAnchor, hs.q_eq_zero, xyModel_isStrictHom hs hℓ⟩

/-- The shifted binary bracket of the generators. -/
theorem xyModel_q_e₁_e₂ {c : PlaneAlg k} (hs : (xyModel c).IsShift s) :
    s.q (ι _ (shift _ _ (0, 1, 0)) * ι _ (shift _ _ (0, 0, 1))) =
      shift _ _ (-(0, 0, 1) + c • (0, -X 1, X 0)) := by
  rw [hs.q_ι_mul_ι 0 _ (mem_xyComplex_zero 1 0), Int.negOnePow_zero, one_smul]
  exact congr_arg _ (xyBracket_e₁_e₂ c)

/-- Different parameters give different `L∞`-algebroids. -/
theorem eq_of_isShift_xyModel {c c' : PlaneAlg k} (hs : (xyModel c).IsShift s)
    (hs' : (xyModel c').IsShift s) : c = c' := by
  have h := (shift _ _).injective ((xyModel_q_e₁_e₂ hs).symm.trans (xyModel_q_e₁_e₂ hs'))
  refine (isRegular_X (R := k) (n := (0 : Fin 2))).right ?_
  simpa using h

/-! ### Comparisons -/

/-- An equation without polynomial solutions. For `y = 0` it is `1 + (x β)' + x β = 0`. If `k`
contains the rational numbers, then its only solution in power series is `x β = exp (-x) - 1`. -/
private theorem xy_equation_ne_zero [Nontrivial k] (α β : PlaneAlg k) :
    1 + β + X 0 * (β + pderiv 0 β) - X 1 * (α + pderiv 0 α) ≠ 0 := by
  intro h
  have key (n : ℕ) (hn : β.coeff (.single 0 (n + 1)) = 0) : β.coeff (.single 0 n) = 0 := by
    rw [Finsupp.single_add] at hn
    have := congr_arg (fun P ↦ P.coeff (.single 0 n + .single 0 1)) h
    simpa [coeff_X_mul', coeff_pderiv, coeff_one, hn] using this
  have hβ : β.coeff (.single 0 0) = 0 :=
    Nat.decreasingInduction (motive := fun n _ ↦ β.coeff (.single 0 n) = 0) (fun n _ ↦ key n)
      (coeff_eq_zero_of_totalDegree_lt (by
        rw [Finsupp.support_single _ (Nat.succ_ne_zero _)]
        simp))
      (Nat.zero_le (β.totalDegree + 1))
  rw [Finsupp.single_zero] at hβ
  simpa [coeff_X_mul', hβ] using congr_arg (fun P ↦ P.coeff 0) h

/-- The first Taylor coefficient of a comparison maps an element `e` of degree zero to `e + α r`,
where `r = (-y, x)`. -/
theorem xy_comparison_F_ι [Algebra ℚ k] (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (hF : ∀ w, shiftHom _ (xyResolution k).p (F.F w) = shiftHom _ (xyResolution k).p (letter _ w))
    (a b : PlaneAlg k) :
    ∃ α, F.F (ι _ (shift _ _ (0, a, b))) = shift _ _ (0, a - X 1 * α, b + X 0 * α) := by
  have hm := F.isHomog_F _ _ (ι_mem_gr (shift_mem_xyComplex a b))
  have hp := hF (ι _ (shift _ _ (0, a, b)))
  rw [letter_ι] at hp
  obtain ⟨⟨h, a', b'⟩, hu⟩ := (shift _ _).surjective (F.F (ι _ (shift _ _ (0, a, b))))
  rw [← hu] at hm hp ⊢
  obtain rfl : h = 0 :=
    (mem_twoTermGr.1 ((xyComplex k).shift_mem.1 hm)).1.resolve_left (by decide)
  obtain ⟨α, hα⟩ := (exact_xyKoszul_xyAug (k := k) ((a', b') - (a, b))).1 <| by
    rw [map_sub, sub_eq_zero]
    exact (shift _ _).injective hp
  refine ⟨α, ?_⟩
  simp only [xyKoszul_apply, Prod.mk_sub_mk, Prod.mk.injEq] at hα
  rw [sub_eq_add_neg, hα.1, hα.2, add_sub_cancel, add_sub_cancel]

/-- **A comparison which is not strict.** Let `s` and `s'` be the `L∞`-algebroids of the explicit
model for the parameters `0` and `1`. There is an `L∞`-morphism `F` from `s` to `s'` over the vector
fields `(x, y) ∂ₓ`, as in `HolFol.exists_adapted_comparison`. For every such `F` the second Taylor
coefficient is not zero on the generators `e₁` and `e₂`. So the higher Taylor coefficients cannot be
omitted from that theorem. Here `k` is a nonzero commutative ring which contains the rational
numbers.

This depends on the polynomial coefficients. Over the holomorphic functions on `ℂ²`, let
`β = (exp (-x) - 1) / x`. Then `(h, a, b) ↦ (exp (-x) h, a - y β b, b + x β b)` is a strict
comparison between the same two structures. -/
theorem exists_xy_comparison [Algebra ℚ k] [Nontrivial k] (hs : (xyModel 0).IsShift s)
    (hs' : (xyModel 1).IsShift s') :
    (∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid, ∀ w,
      shiftHom _ (xyResolution k).p (F.F w) = shiftHom _ (xyResolution k).p (letter _ w)) ∧
    ∀ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      (∀ w, shiftHom _ (xyResolution k).p (F.F w) =
        shiftHom _ (xyResolution k).p (letter _ w)) →
      F.F (ι _ (shift _ _ (0, 1, 0)) * ι _ (shift _ _ (0, 0, 1))) ≠ 0 := by
  obtain ⟨ℓ, hℓ⟩ := (xyAlgebroid k).exists_isShift
  refine ⟨(exists_adapted_comparison (Cdga.isFormAlgebra_ofComm k (PlaneAlg k)) (xyResolution k)
    (xyResolution k) hs.q_eq_d hs'.q_eq_d (xyModel_isStrictHom hs hℓ)
    (xyModel_isStrictHom hs' hℓ)).1, fun F hF h₀ ↦ ?_⟩
  obtain ⟨α, hα⟩ := xy_comparison_F_ι F hF 1 0
  obtain ⟨β, hβ⟩ := xy_comparison_F_ι F hF 0 1
  have hd (a b : PlaneAlg k) : s.q (ι _ (shift _ _ (0, a, b))) = 0 := by
    rw [hs.q_ι, neg_eq_zero, DGModule.twoTerm_d, map_zero]
    exact map_zero (shift _ _)
  -- the equation of an `L∞`-morphism for `e₁` and `e₂`, if the second Taylor coefficient is zero
  have h := F.map_q₂ (shift_mem_xyComplex 1 0) (shift_mem_xyComplex 0 1)
  rw [h₀, hα, hβ, hd, hd, xyModel_q_e₁_e₂ hs, zero_smul, add_zero, map_neg, map_neg, map_neg, hβ,
    hs'.q_ι_mul_ι 0 _ (mem_xyComplex_zero _ _), Int.negOnePow_zero, one_smul, ← map_neg] at h
  simp only [map_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_add] at h
  have h' := congr_arg (fun u : XYModule k ↦ u.2.1) ((shift _ _).injective h)
  refine xy_equation_ne_zero α β ((isRegular_X (R := k) (n := (1 : Fin 2))).left ?_)
  simp [xyModel, xyBracket_apply] at h'
  linear_combination -h'

end Model

section Structures

/-! ### The space of structures -/

open MvPolynomial Opposite Simplicial

universe u

variable {k : Type u} [Field k]
variable {ℓ : LInfAlgebroid (DGModule.ofModule k (PlaneAlg k) (xyIdeal k)).shift.toGrModule}

/-- **The space of structures of the example is contractible**, by Theorem
`thm:adapted-independence`. Its vertices are the `L∞`-algebroids on the Koszul complex with the
Koszul differential for which the resolution is a strict morphism. Here `k` is a field of
characteristic zero. -/
theorem isContractibleKan_xy_structures [CharZero k] (hℓ : (xyAlgebroid k).IsShift ℓ) :
    IsContractibleKan
      (structSSet (xyComplex k).shift ℓ hℓ.q_eq_d (shiftHom _ (xyResolution k).p)) :=
  isContractibleKan_adapted_structures (Cdga.isFormAlgebra_ofComm k (PlaneAlg k)) hℓ
    (xyResolution k)

/-- **The space of structures of the example is not a point.** It has infinitely many vertices,
since the explicit models for different parameters are different. So the structure in the transfer
theorem is not unique, and contractibility is the correct form of its uniqueness. Here `k` is any
field. -/
theorem infinite_xy_structures (hℓ : (xyAlgebroid k).IsShift ℓ) :
    Infinite ((structSSet (xyComplex k).shift ℓ hℓ.q_eq_d
      (shiftHom _ (xyResolution k).p)).obj (op ⦋0⦌)) := by
  obtain ⟨e, -⟩ := structSSet_vertices (xyComplex k).shift ℓ hℓ.q_eq_d
    (shiftHom _ (xyResolution k).p)
  choose S hS using fun c : PlaneAlg k ↦ (xyModel c).exists_isShift
  refine .of_injective (fun c ↦ e ⟨S c, (hS c).q_eq_d, xyModel_isStrictHom (hS c) hℓ⟩)
    fun c c' h ↦ eq_of_isShift_xyModel (hS c) ?_
  rw [show S c = S c' from congr_arg Subtype.val (e.injective h)]
  exact hS c'

end Structures

end HolFol
