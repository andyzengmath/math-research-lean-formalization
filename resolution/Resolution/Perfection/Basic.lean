module

public import Resolution.Germs

/-!
# Locally perfect modules

The image over the smooth functions of a polynomial matrix is *locally perfect* at a point when it
has a finite resolution by free modules of finite rank on some neighborhood of this point. The maps
of such a resolution are matrices of smooth functions on the neighborhood, and exactness is
exactness of the stalks at all its points.

A smooth function on an open set is extended by zero to define its germs (`germOn`). `toSmooth`
restricts the functions defined by polynomials with smooth coefficients to an open subset of the
tube.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

section Germs

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero F] {U : Opens X}

open scoped Classical in
/-- The extension by zero of a function on the open set `U`. Its values can be in any type with a
zero element, for example real numbers or covectors. -/
def extend (f : U → F) (x : X) : F := if h : x ∈ U then f ⟨x, h⟩ else 0

omit [NormedSpace ℝ X] in
theorem extend_of_mem (f : U → F) {x : X} (h : x ∈ U) : extend f x = f ⟨x, h⟩ :=
  dite_eq_left h

omit [NormedSpace ℝ X] in
@[simp] theorem extend_coe (f : U → F) (x : U) : extend f x = f x := extend_of_mem f x.2

omit [NormedSpace ℝ X] in
/-- Near a point of `U`, the extension by zero agrees with every other extension. -/
theorem extend_eventuallyEq {f : U → F} {g : X → F} (h : ∀ x : U, g x = f x) (p : U) :
    extend f =ᶠ[𝓝 (p : X)] g := by
  filter_upwards [U.isOpen.mem_nhds p.2] with x hx
  exact (extend_of_mem f hx).trans (h ⟨x, hx⟩).symm

theorem contDiffOn_extend (f : smoothOn U) : ContDiffOn ℝ ∞ (extend f.1) U := by
  obtain ⟨g, hg, e⟩ := f.2
  exact hg.congr fun x hx ↦ (extend_of_mem f.1 hx).trans (e ⟨x, hx⟩).symm

theorem smoothNear_extend (f : smoothOn U) (p : U) : SmoothNear (extend f.1) (p : X) :=
  .of_contDiffOn (contDiffOn_extend f) U.isOpen p.2

/-- The germ at a point of `U` of a smooth function on `U`. -/
def germOn (p : U) : smoothOn U →+* SmoothGerm (p : X) where
  toFun f := germAt (smoothNear_extend f p)
  map_one' := germAt_eq_iff (hg := .const 1) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    rw [extend_of_mem _ hx]
    rfl
  map_mul' f g := germAt_eq_iff
    (hg := (smoothNear_extend f p).mul (smoothNear_extend g p)) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    simp only [extend_of_mem _ hx]
    rfl
  map_zero' := germAt_eq_iff (hg := .const 0) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    rw [extend_of_mem _ hx]
    rfl
  map_add' f g := germAt_eq_iff
    (hg := (smoothNear_extend f p).add (smoothNear_extend g p)) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    simp only [extend_of_mem _ hx]
    rfl

end Germs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c m n : ℕ}

/-! ### Polynomials as smooth functions on the open subsets of the tube -/

section Tube

variable {U : Opens (E × Coord c)}

/-- The restriction to an open set `U` of the tube of the functions defined by polynomials with
smooth coefficients. -/
def toSmooth (hU : ∀ x ∈ U, x.1 ∈ V) : Poly V c →ₐ[ℝ] smoothOn U where
  toFun P := ⟨fun x ↦ value P x, value P, (contDiffOn_value P).mono hU, fun _ ↦ rfl⟩
  map_one' := Subtype.ext <| funext fun x ↦ by
    change value 1 _ = 1
    rw [value_of_mem _ (hU x x.2), map_one, map_one]
  map_mul' P Q := Subtype.ext <| funext fun x ↦ by
    change value (P * Q) _ = value P _ * value Q _
    simp only [value_of_mem _ (hU x x.2), map_mul]
  map_zero' := Subtype.ext <| funext fun x ↦ by
    change value 0 _ = 0
    rw [value_of_mem _ (hU x x.2), map_zero, map_zero]
  map_add' P Q := Subtype.ext <| funext fun x ↦ by
    change value (P + Q) _ = value P _ + value Q _
    simp only [value_of_mem _ (hU x x.2), map_add]
  commutes' r := Subtype.ext <| funext fun x ↦ by
    change value (algebraMap ℝ (Poly V c) r) _ = r
    rw [value_of_mem _ (hU x x.2), IsScalarTower.algebraMap_apply ℝ (smoothOn V) (Poly V c),
      MvPolynomial.algebraMap_eq, fibre, MvPolynomial.map_C, MvPolynomial.eval_C]
    rfl

@[simp] theorem toSmooth_apply (hU : ∀ x ∈ U, x.1 ∈ V) (P : Poly V c) (x : U) :
    (toSmooth hU P).1 x = value P x := rfl

/-- The functions defined by a polynomial matrix have the germs of this matrix. -/
theorem map_germOn_toSmooth (hU : ∀ x ∈ U, x.1 ∈ V) (A : Matrix (Fin m) (Fin n) (Poly V c)) {s : V}
    {y : Coord c} (h : ((s : E), y) ∈ U) :
    (A.map (toSmooth hU)).map (germOn ⟨_, h⟩) = A.map (toGerm s y) := by
  ext1 i j
  refine (germAt_eq_iff (hf := smoothNear_extend _ ⟨_, h⟩)
    (hg := smoothNear_value (A i j) s y)).mpr ?_
  filter_upwards [U.isOpen.mem_nhds h] with x hx using extend_of_mem _ hx

end Tube

/-! ### Locally perfect images -/

/-- The image of `A` over the smooth functions is locally perfect at `(s₀, y₀)`: on a neighborhood
`U` of this point it has a finite free resolution. The resolution consists of a matrix `P` and
matrices `D 0, D 1, …` of smooth functions on `U`, only finitely many of them of positive size. At
every point `(s, y)` of `U` with `s` in `V` the columns of `P` generate the stalk of the image of
`A`, and the sequence of the stalks is exact. -/
def LocallyPerfect (A : Matrix (Fin m) (Fin n) (Poly V c)) (s₀ : V) (y₀ : Coord c) : Prop :=
  ∃ (U : Opens (E × Coord c)) (rank : ℕ → ℕ) (length : ℕ)
    (P : Matrix (Fin m) (Fin (rank 0)) (smoothOn U))
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)),
    ((s₀ : E), y₀) ∈ U ∧ (∀ i, length ≤ i → rank i = 0) ∧
      ∀ (s : V) (y : Coord c) (h : ((s : E), y) ∈ U),
        LinearMap.range (P.map (germOn ⟨_, h⟩)).mulVecLin = imageAt A s y ∧
        Function.Exact ((D 0).map (germOn ⟨_, h⟩)).mulVec (P.map (germOn ⟨_, h⟩)).mulVec ∧
        ∀ i, Function.Exact ((D (i + 1)).map (germOn ⟨_, h⟩)).mulVec
          ((D i).map (germOn ⟨_, h⟩)).mulVec

end Resolution
