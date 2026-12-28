module

public import Resolution.Analysis.Matrices
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Modules of vector fields on a product tube

A point of the tube is a pair `(s, y)` of a base point and a normal vector, and a vector field on
the tube is a map from `E × Coord c` to itself. A subsheaf of modules of the sheaf of smooth vector
fields is given by its stalks, which are modules of germs over the smooth germs.

The radial Euler field is `euler (s, y) = (0, y)`. A field is homogeneous of weight `w` when its
tangential components have degree `w` and its normal components have degree `w + 1` under the
dilations `y ↦ t y`; then its bracket with the Euler field is `w` times the field.
-/

@[expose] public section

noncomputable section

open Filter Topology VectorField
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c k m : ℕ}

/-! ### The Euler field -/

/-- The radial Euler field `∑ yⱼ ∂/∂yⱼ` of the tube. -/
def euler (x : E × Coord c) : E × Coord c := (0, x.2)

omit [NormedSpace ℝ E] in
theorem euler_zero (s : E) : euler (s, (0 : Coord c)) = 0 := rfl

theorem hasFDerivAt_euler (x : E × Coord c) :
    HasFDerivAt euler ((ContinuousLinearMap.inr ℝ E (Coord c)).comp
      (ContinuousLinearMap.snd ℝ E (Coord c))) x :=
  ((ContinuousLinearMap.inr ℝ E (Coord c)).comp
    (ContinuousLinearMap.snd ℝ E (Coord c))).hasFDerivAt

/-- The bracket with the Euler field is the derivative along the rays, less the normal part. -/
theorem lieBracket_euler (Y : E × Coord c → E × Coord c) (x : E × Coord c) :
    lieBracket ℝ euler Y x = fderiv ℝ Y x (euler x) - (0, (Y x).2) := by
  rw [lieBracket, (hasFDerivAt_euler x).fderiv]
  rfl

theorem lieBracket_euler_smul {f : E × Coord c → ℝ} {Y : E × Coord c → E × Coord c}
    {x : E × Coord c} (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    lieBracket ℝ euler (fun z ↦ f z • Y z) x =
      fderiv ℝ f x (euler x) • Y x + f x • lieBracket ℝ euler Y x :=
  lieBracket_smul_right hf hY

theorem lieBracket_euler_sum {f : Fin k → E × Coord c → ℝ}
    {Y : Fin k → E × Coord c → E × Coord c} {x : E × Coord c}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (hY : ∀ i, DifferentiableAt ℝ (Y i) x) :
    lieBracket ℝ euler (fun z ↦ ∑ i, f i z • Y i z) x =
      ∑ i, (fderiv ℝ (f i) x (euler x) • Y i x + f i x • lieBracket ℝ euler (Y i) x) := by
  have diff (i : Fin k) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun z ↦ f i z • Y i z) x := (hf i).smul (hY i)
  rw [lieBracket_euler, fderiv_fun_sum diff]
  have split : ((0, (∑ i, f i x • Y i x).2) : E × Coord c) = ∑ i, (0, (f i x • Y i x).2) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [split, _root_.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← lieBracket_euler_smul (hf i) (hY i), lieBracket_euler]

/-- A field is homogeneous of weight `w` if its tangential components have degree `w` and its normal
components have degree `w + 1` under normal dilations. -/
def HomogeneousField (w : ℕ) (Y : E × Coord c → E × Coord c) : Prop :=
  ∀ (s : E) (y : Coord c) (t : ℝ),
    Y (s, t • y) = (t ^ w • (Y (s, y)).1, t ^ (w + 1) • (Y (s, y)).2)

/-- A homogeneous field is an eigenvector of the bracket with the Euler field. -/
theorem HomogeneousField.lieBracket_euler {w : ℕ} {Y : E × Coord c → E × Coord c}
    (h : HomogeneousField w Y) {x : E × Coord c} (hY : DifferentiableAt ℝ Y x) :
    lieBracket ℝ euler Y x = (w : ℝ) • Y x := by
  obtain ⟨s, y⟩ := x
  have line : HasDerivAt (fun t : ℝ ↦ (s, t • y)) (euler (s, y)) 1 :=
    (hasDerivAt_const (1 : ℝ) s).prodMk (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
  have left : HasDerivAt (fun t : ℝ ↦ Y (s, t • y)) (fderiv ℝ Y (s, y) (euler (s, y))) 1 := by
    have at_one : HasFDerivAt Y (fderiv ℝ Y (s, y)) (s, (1 : ℝ) • y) := by
      rw [one_smul]
      exact hY.hasFDerivAt
    exact at_one.comp_hasDerivAt 1 line
  have right : HasDerivAt (fun t : ℝ ↦ Y (s, t • y))
      ((w : ℝ) • (Y (s, y)).1, ((w : ℝ) + 1) • (Y (s, y)).2) 1 := by
    have first : HasDerivAt (fun t : ℝ ↦ t ^ w • (Y (s, y)).1) ((w : ℝ) • (Y (s, y)).1) 1 := by
      simpa using (hasDerivAt_pow w (1 : ℝ)).smul_const (Y (s, y)).1
    have second : HasDerivAt (fun t : ℝ ↦ t ^ (w + 1) • (Y (s, y)).2)
        (((w : ℝ) + 1) • (Y (s, y)).2) 1 := by
      simpa using (hasDerivAt_pow (w + 1) (1 : ℝ)).smul_const (Y (s, y)).2
    exact (first.prodMk second).congr_of_eventuallyEq (.of_forall fun t ↦ h s y t)
  rw [Resolution.lieBracket_euler, left.unique right]
  refine Prod.ext ?_ ?_
  · simp
  · simp [add_smul]

/-! ### Modules of germs of vector fields -/

/-- A subsheaf of modules of the sheaf of vector fields on the tube, given by its stalks. -/
abbrev FieldModule (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ) : Type :=
  ∀ p : E × Coord c, Submodule (SmoothGerm p) (Germ (𝓝 p) (E × Coord c))

/-- The module generated by finitely many vector fields. -/
def generated (Y : Fin k → E × Coord c → E × Coord c) : FieldModule E c :=
  fun p ↦ Submodule.span _ (Set.range fun i ↦ (Y i : Germ (𝓝 p) (E × Coord c)))

/-- Near `p` the module is generated by finitely many smooth vector fields. -/
def LocallyFinitelyGenerated (F : FieldModule E c) (p : E × Coord c) : Prop :=
  ∃ (m : ℕ) (G : Fin m → E × Coord c → E × Coord c),
    (∀ i, SmoothNear (G i) p) ∧ ∀ᶠ q in 𝓝 p, F q = generated G q

/-- The stalk at `p` is closed under the bracket with the Euler field. -/
def EulerInvariantAt (F : FieldModule E c) (p : E × Coord c) : Prop :=
  ∀ Y : E × Coord c → E × Coord c, SmoothNear Y p → (Y : Germ (𝓝 p) (E × Coord c)) ∈ F p →
    (lieBracket ℝ euler Y : Germ (𝓝 p) (E × Coord c)) ∈ F p

/-- The members of the module at the point `s` of the zero section are tangent to the zero
section. -/
def TangentAt (F : FieldModule E c) (s : E) : Prop :=
  ∀ Y : E × Coord c → E × Coord c, SmoothNear Y (s, 0) →
    (Y : Germ (𝓝 (s, (0 : Coord c))) (E × Coord c)) ∈ F (s, 0) → (Y (s, 0)).2 = 0

/-- The members of a finitely generated stalk are the combinations of the generators with smooth
coefficients. -/
theorem mem_generated_iff {Y : Fin k → E × Coord c → E × Coord c} {p : E × Coord c}
    {Z : E × Coord c → E × Coord c} :
    (Z : Germ (𝓝 p) (E × Coord c)) ∈ generated Y p ↔
      ∃ f : Fin k → E × Coord c → ℝ, (∀ i, SmoothNear (f i) p) ∧
        Z =ᶠ[𝓝 p] fun x ↦ ∑ i, f i x • Y i x := by
  have combine (f : Fin k → E × Coord c → ℝ) (hf : ∀ i, SmoothNear (f i) p) :
      ∑ i, germAt (hf i) • (Y i : Germ (𝓝 p) (E × Coord c)) =
        ((fun x ↦ ∑ i, f i x • Y i x : E × Coord c → E × Coord c) :
          Germ (𝓝 p) (E × Coord c)) := by
    have sum (t : Finset (Fin k)) :
        ∑ i ∈ t, germAt (hf i) • (Y i : Germ (𝓝 p) (E × Coord c)) =
          ((fun x ↦ ∑ i ∈ t, f i x • Y i x : E × Coord c → E × Coord c) :
            Germ (𝓝 p) (E × Coord c)) := by
      classical
      induction t using Finset.induction_on with
      | empty => rfl
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, ih]
        simp only [Finset.sum_insert hi]
        rfl
    exact sum Finset.univ
  rw [generated, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg⟩
    choose f hf eq using fun i ↦ exists_germAt (g i)
    refine ⟨f, hf, ?_⟩
    simp only [← eq, combine f hf] at hg
    exact (Germ.coe_eq.mp hg).symm
  · rintro ⟨f, hf, eq⟩
    exact ⟨fun i ↦ germAt (hf i), (combine f hf).trans (Germ.coe_eq.mpr eq.symm)⟩

theorem mem_generated (Y : Fin k → E × Coord c → E × Coord c) (p : E × Coord c) (i : Fin k) :
    (Y i : Germ (𝓝 p) (E × Coord c)) ∈ generated Y p :=
  Submodule.subset_span ⟨i, rfl⟩

/-- If the fields `Y` are combinations of the fields `G` near `p`, then the module generated by `Y`
is contained in the module generated by `G` near `p`. -/
theorem eventually_generated_le {Y : Fin k → E × Coord c → E × Coord c}
    {G : Fin m → E × Coord c → E × Coord c} {p : E × Coord c}
    (h : ∀ i, ∃ f : Fin m → E × Coord c → ℝ, (∀ j, SmoothNear (f j) p) ∧
      Y i =ᶠ[𝓝 p] fun x ↦ ∑ j, f j x • G j x) :
    ∀ᶠ q in 𝓝 p, generated Y q ≤ generated G q := by
  choose f hf eq using h
  have smooth : ∀ᶠ q in 𝓝 p, ∀ i j, SmoothNear (f i j) q :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ (hf i j).eventually
  have same : ∀ᶠ q in 𝓝 p, ∀ i, Y i =ᶠ[𝓝 q] fun x ↦ ∑ j, f i j x • G j x :=
    eventually_all.mpr fun i ↦ (eq i).eventuallyEq_nhds
  filter_upwards [smooth, same] with q sq eq'
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact mem_generated_iff.mpr ⟨f i, sq i, eq' i⟩

end Resolution
