module

public import Resolution.Analysis.KoszulBracket
public import Resolution.Higher.Frame
public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# The cotangent Lie algebroid of a Poisson bivector

Let `π` be a Poisson bivector on an open set `U` of a normed space. The sections over `U` of the
cotangent Lie algebroid are the smooth `1`-forms on `U`, with the anchor `α ↦ π♯ α` and the Koszul
bracket. In the algebraic description by sections, this is a Lie–Rinehart algebra over the algebra
of the smooth functions on `U`.

* `PoissonBivector.Forms` is the module of the smooth `1`-forms, and
  `PoissonBivector.cotangentAlgebroid` is its structure of a Lie–Rinehart algebra. The bracket is
  the Koszul bracket (`PoissonBivector.Forms.lie_at`), and a form `α` acts on a function as the
  derivative along `π♯ α` (`PoissonBivector.Forms.lie_apply`).
* The bracket of exact forms is `[df, dg] = d {f, g}` (`PoissonBivector.lie_d_d`). In finite
  dimension, this property and the Leibniz rule determine the bracket
  (`PoissonBivector.eq_lie_of_leibniz`).
* `PoissonBivector.Isotropy` is the isotropy Lie algebra at a point `p`, the kernel of `π♯` in the
  cotangent space. The bracket of two covectors in the kernel is the value at `p` of the bracket of
  any two sections with these values: the value at `p` is a surjective homomorphism from the Lie
  algebra of the sections whose anchor vanishes at `p` (`PoissonBivector.evalIsotropy_surjective`),
  and its kernel consists of the sections that vanish at `p`
  (`PoissonBivector.evalIsotropy_eq_zero_iff`).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace VectorField
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}

/-! ### Smooth forms on an open set -/

/-- The module of the smooth `1`-forms on the open set `U`. -/
def smoothForms (U : Opens X) : Submodule (smoothOn U) (U → X →L[ℝ] ℝ) where
  carrier := {α | ∃ β : X → X →L[ℝ] ℝ, ContDiffOn ℝ ∞ β U ∧ ∀ x : U, β x = α x}
  add_mem' := by
    rintro _ _ ⟨α, hα, eα⟩ ⟨β, hβ, eβ⟩
    exact ⟨fun x ↦ α x + β x, hα.add hβ, fun x ↦ congrArg₂ (· + ·) (eα x) (eβ x)⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiffOn_const, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro f _ ⟨α, hα, eα⟩
    obtain ⟨g, hg, eg⟩ := f.2
    exact ⟨fun x ↦ g x • α x, hg.smul hα, fun x ↦ congrArg₂ (· • ·) (eg x) (eα x)⟩

/-- The extension by zero of a smooth form is smooth near the points of `U`. -/
theorem smoothNear_extend_form (α : smoothForms U) (p : U) :
    SmoothNear (extend α.1) (p : X) := by
  obtain ⟨β, hβ, e⟩ := α.2
  exact (SmoothNear.of_contDiffOn hβ U.isOpen p.2).congr (extend_eventuallyEq e p)

namespace PoissonBivector

variable (P : PoissonBivector U)

/-- The sections over `U` of the cotangent Lie algebroid of the Poisson bivector `P`: the smooth
`1`-forms on `U`. -/
def Forms (_ : PoissonBivector U) : Type := smoothForms U

instance : AddCommGroup P.Forms := inferInstanceAs (AddCommGroup (smoothForms U))

instance : Module (smoothOn U) P.Forms := inferInstanceAs (Module (smoothOn U) (smoothForms U))

instance : Module ℝ P.Forms := Module.compHom P.Forms (algebraMap ℝ (smoothOn U))

instance : IsScalarTower ℝ (smoothOn U) P.Forms where
  smul_assoc r f α := by
    rw [Algebra.smul_def, mul_smul]
    rfl

/-- The covector of a form at a point. -/
def Forms.at {P : PoissonBivector U} (α : P.Forms) (x : U) : X →L[ℝ] ℝ := α.1 x

variable {P}

@[ext] theorem Forms.ext {α β : P.Forms} (h : ∀ x, α.at x = β.at x) : α = β :=
  Subtype.ext (funext h)

theorem Forms.add_at (α β : P.Forms) (x : U) : (α + β).at x = α.at x + β.at x := rfl

theorem Forms.smul_at (f : smoothOn U) (α : P.Forms) (x : U) : (f • α).at x = f.1 x • α.at x := rfl

/-- The extension by zero of a section. -/
private abbrev ext₀ (α : P.Forms) : X → X →L[ℝ] ℝ := extend α.1

private theorem smooth₀ (α : P.Forms) (x : U) : SmoothNear (ext₀ α) (x : X) :=
  smoothNear_extend_form α x

private theorem diff₀ (α : P.Forms) (x : U) : DifferentiableAt ℝ (ext₀ α) (x : X) :=
  (smooth₀ α x).differentiableAt

/-! ### The bracket -/

/-- The Koszul bracket of two sections. -/
def lieForms (α β : P.Forms) : P.Forms :=
  ⟨fun x ↦ koszulBracket P.sharp (extend α.1) (extend β.1) x,
    koszulBracket P.sharp (extend α.1) (extend β.1), fun x hx ↦
      (P.smoothNear_koszulBracket hx (smoothNear_extend_form α ⟨x, hx⟩)
        (smoothNear_extend_form β ⟨x, hx⟩)).contDiffAt.contDiffWithinAt, fun _ ↦ rfl⟩

/-- The bracket of two sections is the Koszul bracket of any two forms that extend them. -/
theorem lieForms_at {α β : P.Forms} {g h : X → X →L[ℝ] ℝ} (hg : ∀ x : U, g x = α.at x)
    (hh : ∀ x : U, h x = β.at x) (x : U) :
    (lieForms α β).at x = koszulBracket P.sharp g h x :=
  koszulBracket_congr (extend_eventuallyEq hg x) (extend_eventuallyEq hh x)

private theorem lieForms_add_right (α β γ : P.Forms) :
    lieForms α (β + γ) = lieForms α β + lieForms α γ := by
  refine Forms.ext fun x ↦ (lieForms_at (extend_coe α.1)
    (h := fun z ↦ extend β.1 z + extend γ.1 z) (fun z ↦ ?_) x).trans
      (P.koszulBracket_add x.2 (diff₀ α x) (diff₀ β x) (diff₀ γ x))
  rw [extend_coe, extend_coe]
  rfl

private theorem lieForms_skew (α β : P.Forms) : lieForms α β = -lieForms β α :=
  Forms.ext fun x ↦ P.koszulBracket_skew x.2 (diff₀ α x) (diff₀ β x)

private theorem lieForms_add_left (α β γ : P.Forms) :
    lieForms (α + β) γ = lieForms α γ + lieForms β γ := by
  rw [lieForms_skew, lieForms_add_right, neg_add, ← lieForms_skew, ← lieForms_skew]

private theorem lieForms_self (α : P.Forms) : lieForms α α = 0 :=
  Forms.ext fun x ↦ P.koszulBracket_self x.2 (diff₀ α x)

private theorem lieForms_jacobi (α β γ : P.Forms) :
    lieForms α (lieForms β γ) = lieForms (lieForms α β) γ + lieForms β (lieForms α γ) := by
  refine Forms.ext fun x ↦ ?_
  have self (α : P.Forms) (z : U) : ext₀ α z = α.at z := extend_coe α.1 z
  have double (α β : P.Forms) (z : U) :
      koszulBracket P.sharp (ext₀ α) (ext₀ β) z = (lieForms α β).at z := rfl
  rw [Forms.add_at, lieForms_at (self α) (double β γ), lieForms_at (double α β) (self γ),
    lieForms_at (self β) (double α γ)]
  exact P.koszulBracket_jacobi x.2 (smooth₀ α x) (smooth₀ β x) (smooth₀ γ x)

instance : LieRing P.Forms where
  bracket := lieForms
  add_lie := by exact lieForms_add_left
  lie_add := by exact lieForms_add_right
  lie_self := by exact lieForms_self
  leibniz_lie := by exact lieForms_jacobi

/-- The bracket of two sections is the Koszul bracket of any two forms that extend them. -/
theorem Forms.lie_at {α β : P.Forms} {g h : X → X →L[ℝ] ℝ} (hg : ∀ x : U, g x = α.at x)
    (hh : ∀ x : U, h x = β.at x) (x : U) : (⁅α, β⁆ : P.Forms).at x = koszulBracket P.sharp g h x :=
  lieForms_at hg hh x

/-! ### The anchor -/

/-- The vector field `π♯ α` of a section `α`, extended by zero. -/
def sharpField (α : P.Forms) (x : X) : X := P.sharp x (extend α.1 x)

theorem sharpField_coe (α : P.Forms) (x : U) : sharpField α x = P.sharp x (α.at x) :=
  congrArg (P.sharp x) (extend_coe α.1 x)

theorem contDiffOn_sharpField (α : P.Forms) : ContDiffOn ℝ ∞ (sharpField α) U := fun x hx ↦
  ((P.smoothNear_sharp hx).clm_apply
    (smoothNear_extend_form α ⟨x, hx⟩)).contDiffAt.contDiffWithinAt

/-- The derivative of a function along the field `π♯ α`. -/
def anchorForms (α : P.Forms) : Derivation ℝ (smoothOn U) (smoothOn U) :=
  alongFieldOn (contDiffOn_sharpField α)

/-- The anchor at a point, computed with any function that extends the given one. -/
theorem anchorForms_apply (α : P.Forms) {f : smoothOn U} {g : X → ℝ} (h : ∀ x : U, g x = f.1 x)
    (x : U) : (anchorForms α f).1 x = fderiv ℝ g x (P.sharp x (α.at x)) :=
  (alongFieldOn_apply _ h x).trans (congrArg _ (sharpField_coe α x))

private theorem anchorForms_lie (α β : P.Forms) (f : smoothOn U) :
    anchorForms α (anchorForms β f) =
      anchorForms ⁅α, β⁆ f + anchorForms β (anchorForms α f) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have near := U.isOpen.mem_nhds x.2
  have value (α : P.Forms) (x : U) :
      fderiv ℝ (extend f.1) x (sharpField α x) = (anchorForms α f).1 x := rfl
  have bracket := fderiv_apply_lieBracket ((contDiffOn_extend f).contDiffAt near) (by simp)
    (((contDiffOn_sharpField α).contDiffAt near).differentiableAt (by simp))
    (((contDiffOn_sharpField β).contDiffAt near).differentiableAt (by simp))
  have anchor : lieBracket ℝ (sharpField α) (sharpField β) x =
      P.sharp x ((⁅α, β⁆ : P.Forms).at x) :=
    (P.sharp_koszulBracket x.2 (diff₀ α x) (diff₀ β x)).symm
  rw [anchor, ← anchorForms_apply ⁅α, β⁆ (extend_coe f.1)] at bracket
  change _ = (anchorForms ⁅α, β⁆ f).1 x + (anchorForms β (anchorForms α f)).1 x
  rw [anchorForms_apply α (g := fun z ↦ fderiv ℝ (extend f.1) z (sharpField β z)) (value β),
    anchorForms_apply β (g := fun z ↦ fderiv ℝ (extend f.1) z (sharpField α z)) (value α), bracket,
    sharpField_coe, sharpField_coe, sub_add_cancel]

private theorem anchorForms_add (α β : P.Forms) (f : smoothOn U) :
    anchorForms (α + β) f = anchorForms α f + anchorForms β f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change _ = (anchorForms α f).1 x + (anchorForms β f).1 x
  rw [anchorForms_apply _ (extend_coe f.1), anchorForms_apply _ (extend_coe f.1),
    anchorForms_apply _ (extend_coe f.1), Forms.add_at, map_add, map_add]

private theorem anchorForms_smul (g : smoothOn U) (α : P.Forms) (f : smoothOn U) :
    anchorForms (g • α) f = g * anchorForms α f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change _ = g.1 x * (anchorForms α f).1 x
  rw [anchorForms_apply _ (extend_coe f.1), anchorForms_apply _ (extend_coe f.1), Forms.smul_at,
    map_smul, map_smul, smul_eq_mul]

instance : LieRingModule P.Forms (smoothOn U) where
  bracket α f := anchorForms α f
  add_lie := by exact anchorForms_add
  lie_add α := by exact map_add (anchorForms α)
  leibniz_lie := by exact anchorForms_lie

/-- The action of a section on a function is the derivative along the field `π♯ α`. -/
theorem Forms.lie_apply (α : P.Forms) {f : smoothOn U} {g : X → ℝ} (h : ∀ x : U, g x = f.1 x)
    (x : U) : (⁅α, f⁆ : smoothOn U).1 x = fderiv ℝ g x (P.sharp x (α.at x)) :=
  anchorForms_apply α h x

private theorem lieForms_smul (α β : P.Forms) (f : smoothOn U) :
    lieForms α (f • β) = f • lieForms α β + anchorForms α f • β := by
  refine Forms.ext fun x ↦ ?_
  rw [Forms.add_at, Forms.smul_at, Forms.smul_at, anchorForms_apply α (extend_coe f.1),
    lieForms_at (extend_coe α.1) (h := fun z ↦ extend f.1 z • ext₀ β z)
      fun z ↦ congrArg₂ (· • ·) (extend_coe f.1 z) (extend_coe β.1 z)]
  refine (P.koszulBracket_smul x.2 (diff₀ α x) (differentiableAt_extend f x) (diff₀ β x)).trans ?_
  rw [extend_coe, show ext₀ α x = α.at x from extend_coe α.1 x,
    show ext₀ β x = β.at x from extend_coe β.1 x]
  rfl

instance : LieRinehartRing (smoothOn U) P.Forms where
  lie_smul_eq_mul' f g α := by exact anchorForms_smul f α g
  leibniz_mul_right' α f g := by
    refine ((anchorForms α).leibniz f g).trans ?_
    rw [smul_eq_mul, smul_eq_mul, mul_comm g]
    rfl
  leibniz_smul_right' α β f := by exact lieForms_smul α β f

instance : LieAlgebra ℝ P.Forms where
  lie_smul r α β := by
    rw [← algebraMap_smul (smoothOn U) r β, LieRinehartRing.leibniz_smul_right,
      ← algebraMap_smul (smoothOn U) r ⁅α, β⁆]
    have zero : (⁅α, algebraMap ℝ (smoothOn U) r⁆ : smoothOn U) = 0 :=
      (anchorForms α).map_algebraMap r
    rw [zero, zero_smul, add_zero]

/-- **The cotangent Lie algebroid.** The smooth `1`-forms on `U` with the Koszul bracket and the
anchor `α ↦ π♯ α` are a Lie–Rinehart algebra over the smooth functions on `U`. -/
instance cotangentAlgebroid : LieRinehartAlgebra ℝ (smoothOn U) P.Forms where
  smul_lie r α f := by
    rw [← algebraMap_smul (smoothOn U) r α, LieRinehartRing.lie_smul_eq_mul, Algebra.smul_def]
  lie_smul r α f := by exact (anchorForms α).map_smul r f

/-! ### Exact forms -/

variable (P) in
/-- The differential of a smooth function, as a section of the cotangent Lie algebroid. -/
def d : smoothOn U →ₗ[ℝ] P.Forms where
  toFun f := ⟨fun x ↦ fderiv ℝ (extend f.1) x, fderiv ℝ (extend f.1),
    (contDiffOn_extend f).fderiv_of_isOpen U.isOpen (by simp), fun _ ↦ rfl⟩
  map_add' f g := Forms.ext fun x ↦ (fderiv_extend (g := fun z ↦ extend f.1 z + extend g.1 z)
    (fun z ↦ by simp) x).trans
      (fderiv_fun_add (differentiableAt_extend f x) (differentiableAt_extend g x))
  map_smul' r f := Forms.ext fun x ↦ (fderiv_extend (g := fun z ↦ r • extend f.1 z)
    (fun z ↦ by simp) x).trans (fderiv_fun_const_smul (differentiableAt_extend f x) r)

/-- The differential at a point, computed with any function that extends the given one. -/
theorem d_at {f : smoothOn U} {g : X → ℝ} (h : ∀ x : U, g x = f.1 x) (x : U) :
    (P.d f).at x = fderiv ℝ g x := fderiv_extend h x

/-- The anchor of `df` is the Hamiltonian derivation `{f, ·}`. -/
theorem lie_d_apply (f g : smoothOn U) (x : U) :
    (⁅P.d f, g⁆ : smoothOn U).1 x = bivectorBracket P.sharp (extend f.1) (extend g.1) x :=
  Forms.lie_apply _ (extend_coe g.1) x

/-- **The bracket of exact forms**: `[df, dg] = d {f, g}`, where `{f, g}` is the derivative of `g`
along `π♯ df`. -/
theorem lie_d_d (f g : smoothOn U) : ⁅P.d f, P.d g⁆ = P.d ⁅P.d f, g⁆ := by
  refine Forms.ext fun x ↦ ?_
  rw [Forms.lie_at (g := fderiv ℝ (extend f.1)) (h := fderiv ℝ (extend g.1)) (fun _ ↦ rfl)
    fun _ ↦ rfl, P.koszulBracket_fderiv x.2 (smoothNear_extend f x) (smoothNear_extend g x)]
  exact (d_at (fun z ↦ (lie_d_apply f g z).symm) x).symm

variable (P) in
/-- The exact forms generate the module of the smooth `1`-forms on an open set of a
finite-dimensional space. -/
theorem span_range_d [FiniteDimensional ℝ X] :
    Submodule.span (smoothOn U) (Set.range P.d) = ⊤ := by
  let e := Module.finBasis ℝ X
  let l (i) : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  let c (i) : smoothOn U := ⟨fun x ↦ l i x, l i, (l i).contDiff.contDiffOn, fun _ ↦ rfl⟩
  refine eq_top_iff.mpr fun α _ ↦ ?_
  let a (i) : smoothOn U := ⟨fun x ↦ α.at x (e i), fun x ↦ extend α.1 x (e i), fun x hx ↦
    ((smoothNear_extend_form α ⟨x, hx⟩).clm_apply (.const _)).contDiffAt.contDiffWithinAt,
      fun x ↦ congrArg (· (e i)) (extend_coe α.1 x)⟩
  have sum : α = ∑ i, a i • P.d (c i) := by
    refine Forms.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have eval : (∑ i, a i • P.d (c i)).at x = ∑ i, α.at x (e i) • l i := by
      refine (map_sum (⟨⟨fun β : P.Forms ↦ β.at x, rfl⟩, fun _ _ ↦ rfl⟩ :
        P.Forms →+ (X →L[ℝ] ℝ)) _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact congrArg (α.at x (e i) • ·) ((d_at (f := c i) (g := l i) (fun _ ↦ rfl) x).trans
        (l i).fderiv)
    rw [eval, _root_.sum_apply]
    conv_lhs => rw [← e.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [sum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c i, rfl⟩)

/-- **Uniqueness of the bracket.** In finite dimension, the Koszul bracket is the only additive and
skew-symmetric bracket of smooth `1`-forms that satisfies the Leibniz rule for the anchor `π♯` and
`[df, dg] = d {f, g}` for all smooth functions. -/
theorem eq_lie_of_leibniz [FiniteDimensional ℝ X] {b : P.Forms → P.Forms → P.Forms}
    (add : ∀ α β γ, b α (β + γ) = b α β + b α γ) (skew : ∀ α β, b α β = -b β α)
    (leibniz : ∀ α (f : smoothOn U) β, b α (f • β) = f • b α β + (⁅α, f⁆ : smoothOn U) • β)
    (exact : ∀ f g, b (P.d f) (P.d g) = P.d ⁅P.d f, g⁆) (α β : P.Forms) : b α β = ⁅α, β⁆ := by
  -- two brackets with the same first argument agree if they agree on exact forms
  have extend {α : P.Forms} (h : ∀ g, b α (P.d g) = ⁅α, P.d g⁆) (β : P.Forms) :
      b α β = ⁅α, β⁆ := by
    have mem : β ∈ Submodule.span (smoothOn U) (Set.range P.d) := by
      rw [span_range_d]
      trivial
    induction mem using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨g, rfl⟩ := hβ
      exact h g
    | zero =>
      have zero := add α 0 0
      rw [add_zero] at zero
      rw [lie_zero]
      exact left_eq_add.mp zero
    | add β γ _ _ hβ hγ => rw [add, hβ, hγ, lie_add]
    | smul f β _ hβ => rw [leibniz, hβ, LieRinehartRing.leibniz_smul_right]
  refine extend (fun g ↦ ?_) β
  rw [skew, extend (fun f ↦ (exact g f).trans (lie_d_d g f).symm) α, lie_skew]

/-! ### The isotropy -/

/-- If the vectors `π♯ α` and `π♯ β` vanish at the point `x`, then the value of `[α, β]` at `x` is
the bracket `covectorBracket` of the values of `α` and `β` at `x`. So it only depends on these
values. -/
theorem Forms.lie_at_of_sharp_eq_zero {α β : P.Forms} {x : U} (hα : P.sharp x (α.at x) = 0)
    (hβ : P.sharp x (β.at x) = 0) :
    (⁅α, β⁆ : P.Forms).at x = covectorBracket P.sharp x (α.at x) (β.at x) := by
  rw [Forms.lie_at (extend_coe α.1) (extend_coe β.1),
    P.koszulBracket_eq x.2 (diff₀ α x) (diff₀ β x), show ext₀ α x = α.at x from
      extend_coe α.1 x, show ext₀ β x = β.at x from extend_coe β.1 x, hα, hβ, map_zero,
    map_zero, sub_zero, zero_add]

/-- The bracket of two covectors in the kernel of the anchor belongs to the kernel. -/
theorem sharp_covectorBracket {x : X} (hx : x ∈ U) {a b : X →L[ℝ] ℝ} (ha : P.sharp x a = 0)
    (hb : P.sharp x b = 0) : P.sharp x (covectorBracket P.sharp x a b) = 0 := by
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr fun c ↦ ?_
  have jacobi := P.jacobi_covectors hx a b c
  rw [ha, hb] at jacobi
  rw [P.apply_sharp hx, covectorBracket_apply, neg_eq_zero]
  simpa using jacobi

/-- A covector as a constant form. -/
def constant (P : PoissonBivector U) (a : X →L[ℝ] ℝ) : P.Forms :=
  ⟨fun _ ↦ a, fun _ ↦ a, contDiffOn_const, fun _ ↦ rfl⟩

/-- **The isotropy Lie algebra of the cotangent Lie algebroid** at the point `p`: the kernel of the
anchor `π♯` in the cotangent space at `p`. -/
def Isotropy (P : PoissonBivector U) (p : U) : Type :=
  LinearMap.ker (P.sharp p : (X →L[ℝ] ℝ) →ₗ[ℝ] X)

section Isotropy

variable {p : U}

instance : AddCommGroup (P.Isotropy p) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (P.sharp p : (X →L[ℝ] ℝ) →ₗ[ℝ] X)))

instance : Module ℝ (P.Isotropy p) :=
  inferInstanceAs (Module ℝ (LinearMap.ker (P.sharp p : (X →L[ℝ] ℝ) →ₗ[ℝ] X)))

/-- The covector of an element of the isotropy. -/
def Isotropy.covector (u : P.Isotropy p) : X →L[ℝ] ℝ := u.1

@[ext] theorem Isotropy.ext {u v : P.Isotropy p} (h : u.covector = v.covector) : u = v :=
  Subtype.ext h

theorem Isotropy.sharp_covector (u : P.Isotropy p) : P.sharp p u.covector = 0 := u.2

/-- The bracket of two elements of the isotropy. -/
def isotropyLie (u v : P.Isotropy p) : P.Isotropy p :=
  ⟨covectorBracket P.sharp p u.covector v.covector,
    sharp_covectorBracket p.2 u.sharp_covector v.sharp_covector⟩

/-- The bracket of two elements of the isotropy is the value of the bracket of two sections. -/
private theorem isotropyLie_eq {α β : P.Forms} {u v : P.Isotropy p} (hα : α.at p = u.covector)
    (hβ : β.at p = v.covector) : (isotropyLie u v).covector = (⁅α, β⁆ : P.Forms).at p := by
  rw [Forms.lie_at_of_sharp_eq_zero (hα ▸ u.sharp_covector) (hβ ▸ v.sharp_covector), hα, hβ]
  rfl

private theorem pair (u v : P.Isotropy p) :
    (⁅P.constant u.covector, P.constant v.covector⁆ : P.Forms).at p = (isotropyLie u v).covector :=
  (isotropyLie_eq (α := P.constant u.covector) (β := P.constant v.covector) rfl rfl).symm

/-- The bracket is the value at `p` of the bracket of sections: the Lie algebra structure comes from
the Lie algebroid. -/
instance : LieRing (P.Isotropy p) where
  bracket := isotropyLie
  add_lie u v w := by
    have sum : (P.constant u.covector + P.constant v.covector).at p = (u + v).covector := rfl
    refine Isotropy.ext ((isotropyLie_eq (β := P.constant w.covector) sum rfl).trans ?_)
    rw [add_lie, Forms.add_at, pair, pair]
    rfl
  lie_add u v w := by
    have sum : (P.constant v.covector + P.constant w.covector).at p = (v + w).covector := rfl
    refine Isotropy.ext ((isotropyLie_eq (α := P.constant u.covector) rfl sum).trans ?_)
    rw [lie_add, Forms.add_at, pair, pair]
    rfl
  lie_self u := by
    refine Isotropy.ext ((pair u u).symm.trans ?_)
    rw [lie_self]
    rfl
  leibniz_lie u v w := by
    let α := P.constant u.covector
    let β := P.constant v.covector
    let γ := P.constant w.covector
    refine Isotropy.ext ((isotropyLie_eq (α := α) (β := ⁅β, γ⁆) rfl (pair v w)).trans ?_)
    rw [leibniz_lie, Forms.add_at, ← isotropyLie_eq (u := isotropyLie u v) (v := w) (pair u v) rfl,
      ← isotropyLie_eq (u := v) (v := isotropyLie u w) rfl (pair u w)]
    rfl

instance : LieAlgebra ℝ (P.Isotropy p) where
  lie_smul r u v := by
    refine Isotropy.ext (ContinuousLinearMap.ext fun w ↦ ?_)
    rfl

theorem Isotropy.lie_covector (u v : P.Isotropy p) :
    (⁅u, v⁆ : P.Isotropy p).covector = covectorBracket P.sharp p u.covector v.covector := rfl

/-- The bracket of the isotropy in terms of functions: `[d_p g, d_p h] = d_p {g, h}`, if `d_p g` and
`d_p h` are in the kernel of `π♯`. At a point where the bivector vanishes, this is the linearization
of the Poisson structure. -/
theorem Isotropy.lie_covector_eq_fderiv {u v : P.Isotropy p} {g h : X → ℝ}
    (hg : SmoothNear g (p : X)) (hh : SmoothNear h (p : X))
    (hu : fderiv ℝ g (p : X) = u.covector) (hv : fderiv ℝ h (p : X) = v.covector) :
    (⁅u, v⁆ : P.Isotropy p).covector = fderiv ℝ (bivectorBracket P.sharp g h) (p : X) := by
  rw [← P.koszulBracket_fderiv p.2 hg hh, P.koszulBracket_eq p.2 hg.fderiv.differentiableAt
    hh.fderiv.differentiableAt, hu, hv, u.sharp_covector, v.sharp_covector, map_zero, map_zero,
    sub_zero, zero_add, Isotropy.lie_covector]

end Isotropy

/-- The Lie algebra of the sections `α` such that the vector `π♯ α` vanishes at the point `p`. -/
def stabilizer (P : PoissonBivector U) (p : U) : LieSubalgebra ℝ P.Forms where
  carrier := {α | P.sharp p (α.at p) = 0}
  add_mem' {α β} hα hβ := by
    change P.sharp p (α.at p + β.at p) = 0
    rw [map_add, hα, hβ, add_zero]
  zero_mem' := map_zero (P.sharp p)
  smul_mem' r α hα := by
    change P.sharp p (r • α.at p) = 0
    rw [map_smul, hα, smul_zero]
  lie_mem' {α β} hα hβ := by
    change P.sharp p ((⁅α, β⁆ : P.Forms).at p) = 0
    rw [Forms.lie_at_of_sharp_eq_zero hα hβ]
    exact sharp_covectorBracket p.2 hα hβ

/-- The value at the point `p` of the sections in the stabilizer, as a homomorphism of Lie algebras
to the isotropy. -/
def evalIsotropy (P : PoissonBivector U) (p : U) : P.stabilizer p →ₗ⁅ℝ⁆ P.Isotropy p where
  toFun α := ⟨α.1.at p, α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {α β} := Isotropy.ext (Forms.lie_at_of_sharp_eq_zero α.2 β.2)

/-- **The isotropy as a quotient.** The value at `p` maps the Lie algebra of the sections whose
anchor vanishes at `p` onto the isotropy. -/
theorem evalIsotropy_surjective (P : PoissonBivector U) (p : U) :
    Function.Surjective (P.evalIsotropy p) :=
  fun u ↦ ⟨⟨P.constant u.covector, u.sharp_covector⟩, rfl⟩

/-- The kernel of the homomorphism `evalIsotropy` consists of the sections that vanish at `p`. -/
theorem evalIsotropy_eq_zero_iff (P : PoissonBivector U) (p : U) {α : P.stabilizer p} :
    P.evalIsotropy p α = 0 ↔ α.1.at p = 0 := Subtype.ext_iff

end PoissonBivector

end Resolution
