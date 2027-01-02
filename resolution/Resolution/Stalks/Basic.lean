module

public import Resolution.Analysis.Local
public import Resolution.Perfection.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Resolution.Analysis.Taylor

/-!
# The stalks of the sheaf of polynomials

The rings `Poly V c` of the polynomials in `c` normal variables with smooth coefficients on the open
sets `V` of the parameter space have a direct limit at every parameter `s`. It is the ring
`PolyGerm s c` of the polynomials whose coefficients are germs of smooth functions at `s`. This is
the stalk at `s` of the sheaf `𝒫` of the polynomials in the normal variables.

* The homomorphism `toPolyGerm s` from `Poly V c` to the stalk replaces the coefficients by their
  germs. Every finite family of elements of the stalk comes from a neighborhood of `s`
  (`exists_toPolyGerm_eq`), and two finite families over `V` are equal in the stalk if and only if
  they are equal on a neighborhood of `s` (`toPolyGerm_eq_iff`). So the stalk has the universal
  property of the direct limit (`existsUnique_polyGerm_lift`).
* An element of the stalk defines a germ of a smooth function at the point `(s, y)` of the tube.
  This homomorphism `valueGerm s y` is injective (`valueGerm_injective`), and it makes the smooth
  germs at `(s, y)` an algebra over the stalk. Its composition with `toPolyGerm s` is the
  homomorphism `toGerm s y` (`valueGerm_toPolyGerm`).
* The stalk at `s` of the image of a polynomial matrix is the image `polyImageAt A s` of the matrix
  over `PolyGerm s c` (`mem_polyImageAt_iff`), and the stalk of the cokernel is the quotient by this
  image (`toPolyGerm_mem_polyImageAt_iff`).
* A graded complex is exact over the polynomials on all open subsets of `V` if and only if it is
  exact over the stalks at all points of `V` (`GradedComplex.polynomialExact_iff_stalkExact`).
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial TopologicalSpace Topology
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' V'' : Opens E} {c m n : ℕ}

/-! ### Germs of smooth functions of the parameters -/

/-- Two smooth functions on `V` have the same germ at a point of `V` if and only if they agree at
all points near it. -/
theorem germOn_eq_iff {s : V} {f g : smoothOn V} :
    germOn s f = germOn s g ↔ ∀ᶠ x in 𝓝 (s : E), ∀ h : x ∈ V, f.1 ⟨x, h⟩ = g.1 ⟨x, h⟩ := by
  refine (germAt_eq_iff (hf := smoothNear_extend f s) (hg := smoothNear_extend g s)).trans
    ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · filter_upwards [e] with x hx h
    rwa [extend_of_mem _ h, extend_of_mem _ h] at hx
  · filter_upwards [e, V.isOpen.mem_nhds s.2] with x hx h
    rw [extend_of_mem _ h, extend_of_mem _ h, hx h]

/-- The germ of a smooth function does not change under restriction to a smaller open set. -/
theorem germOn_restrict (le : V' ≤ V) (s : V') (f : smoothOn V) :
    germOn s (restrict le f) = germOn (⟨s, le s.2⟩ : V) f := by
  refine (germAt_eq_iff (hf := smoothNear_extend (restrict le f) s)
    (hg := smoothNear_extend f (⟨s, le s.2⟩ : V))).mpr ?_
  filter_upwards [V'.isOpen.mem_nhds s.2] with x hx
  rw [extend_of_mem _ hx, extend_of_mem _ (le hx)]
  rfl

/-- Every germ at a point of `V` is the germ of a smooth function on an open subset of `V`. -/
theorem exists_germOn_eq (s : V) (g : SmoothGerm (s : E)) :
    ∃ (V' : Opens E) (_ : V' ≤ V) (hs : (s : E) ∈ V') (f : smoothOn V'),
      germOn (⟨s, hs⟩ : V') f = g := by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  obtain ⟨U, op, mem, smooth⟩ := hf.exists_isOpen
  let W : Opens E := ⟨U, op⟩ ⊓ V
  have hW : (s : E) ∈ W := ⟨mem, s.2⟩
  let f' : smoothOn W := ⟨fun x ↦ f x, f, smooth.mono fun x hx ↦ hx.1, fun _ ↦ rfl⟩
  refine ⟨W, inf_le_right, hW, f',
    (germAt_eq_iff (hf := smoothNear_extend f' ⟨s, hW⟩) (hg := hf)).mpr ?_⟩
  filter_upwards [W.isOpen.mem_nhds hW] with x hx using extend_of_mem _ hx

/-! ### The stalk -/

/-- The stalk at the parameter `s` of the sheaf of the polynomials in `c` normal variables with
smooth coefficients: the ring of the polynomials whose coefficients are germs of smooth functions at
`s`. -/
abbrev PolyGerm (s : E) (c : ℕ) : Type := MvPolynomial (Fin c) (SmoothGerm s)

/-- The homomorphism from the polynomials over `V` to the stalk at a point `s` of `V`. It replaces
the coefficients by their germs at `s`. -/
def toPolyGerm (s : V) : Poly V c →+* PolyGerm (s : E) c := MvPolynomial.map (germOn s)

@[simp] theorem coeff_toPolyGerm (s : V) (P : Poly V c) (k : Fin c →₀ ℕ) :
    (toPolyGerm s P).coeff k = germOn s (P.coeff k) :=
  MvPolynomial.coeff_map _ _ _

/-- The homomorphisms to the stalk are compatible with the restriction of the parameters. -/
theorem toPolyGerm_shrink (le : V' ≤ V) (s : V') (P : Poly V c) :
    toPolyGerm s (shrink le P) = toPolyGerm (⟨s, le s.2⟩ : V) P :=
  MvPolynomial.ext _ _ fun k ↦ by
    rw [coeff_toPolyGerm, coeff_toPolyGerm, coeff_shrink, germOn_restrict]

theorem map_toPolyGerm_shrink (le : V' ≤ V) (s : V') (A : Matrix (Fin m) (Fin n) (Poly V c)) :
    (A.map (shrink le)).map (toPolyGerm s) = A.map (toPolyGerm (⟨s, le s.2⟩ : V)) :=
  Matrix.ext fun a b ↦ toPolyGerm_shrink le s (A a b)

private theorem exists_toPolyGerm_eq_single (s : V) (g : PolyGerm (s : E) c) :
    ∃ (V' : Opens E) (_ : V' ≤ V) (hs : (s : E) ∈ V') (P : Poly V' c),
      toPolyGerm (⟨s, hs⟩ : V') P = g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨V', le, hs, f, rfl⟩ := exists_germOn_eq s a
    exact ⟨V', le, hs, C f, MvPolynomial.map_C _ _⟩
  | add p q hp hq =>
    obtain ⟨V₁, le₁, h₁, P, rfl⟩ := hp
    obtain ⟨V₂, le₂, h₂, Q, rfl⟩ := hq
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans le₁, ⟨h₁, h₂⟩,
      shrink inf_le_left P + shrink inf_le_right Q, ?_⟩
    rw [map_add, toPolyGerm_shrink, toPolyGerm_shrink]
  | mul_X p i hp =>
    obtain ⟨V', le, hs, P, rfl⟩ := hp
    exact ⟨V', le, hs, P * X i, by rw [map_mul, toPolyGerm, MvPolynomial.map_X]⟩

/-- **Elements of the stalk.** Every finite family of elements of the stalk at `s` comes from
polynomials over one open neighborhood of `s` in `V`. -/
theorem exists_toPolyGerm_eq {ι : Type*} [Finite ι] (s : V) (g : ι → PolyGerm (s : E) c) :
    ∃ (V' : Opens E) (_ : V' ≤ V) (hs : (s : E) ∈ V') (P : ι → Poly V' c),
      ∀ i, toPolyGerm (⟨s, hs⟩ : V') (P i) = g i := by
  choose W le hs P hP using fun i ↦ exists_toPolyGerm_eq_single s (g i)
  let V' : Opens E := ⟨⋂ i, (W i : Set E), isOpen_iInter_of_finite fun i ↦ (W i).isOpen⟩ ⊓ V
  have le' (i : ι) : V' ≤ W i := fun x hx ↦ Set.mem_iInter.mp hx.1 i
  exact ⟨V', inf_le_right, ⟨Set.mem_iInter.mpr hs, s.2⟩, fun i ↦ shrink (le' i) (P i),
    fun i ↦ (toPolyGerm_shrink _ _ _).trans (hP i)⟩

/-- **Equality in the stalk.** Two finite families of polynomials over `V` are equal in the stalk at
`s` if and only if their restrictions to an open neighborhood of `s` in `V` are equal. In
particular, a polynomial that is zero in the stalk is zero over a neighborhood of `s`. -/
theorem toPolyGerm_eq_iff {ι : Type*} [Finite ι] {s : V} {P Q : ι → Poly V c} :
    (∀ i, toPolyGerm s (P i) = toPolyGerm s (Q i)) ↔
      ∃ (V' : Opens E) (le : V' ≤ V), (s : E) ∈ V' ∧ ∀ i, shrink le (P i) = shrink le (Q i) := by
  classical
  constructor
  · intro h
    have near : ∀ᶠ x in 𝓝 (s : E), ∀ i, ∀ k ∈ (P i).support ∪ (Q i).support, ∀ hx : x ∈ V,
        ((P i).coeff k).1 ⟨x, hx⟩ = ((Q i).coeff k).1 ⟨x, hx⟩ :=
      eventually_all.mpr fun i ↦ (Finset.eventually_all _).mpr fun k _ ↦ germOn_eq_iff.mp <| by
        simpa using congrArg (fun p ↦ p.coeff k) (h i)
    obtain ⟨U, hU, op, mem⟩ := eventually_nhds_iff.mp near
    refine ⟨⟨U, op⟩ ⊓ V, inf_le_right, ⟨mem, s.2⟩, fun i ↦ MvPolynomial.ext _ _ fun k ↦ ?_⟩
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [coeff_shrink, coeff_shrink, restrict_apply, restrict_apply]
    by_cases hk : k ∈ (P i).support ∪ (Q i).support
    · exact hU x x.2.1 i k hk x.2.2
    · rw [Finset.mem_union, not_or, notMem_support_iff, notMem_support_iff] at hk
      rw [hk.1, hk.2]
  · rintro ⟨V', le, hs, h⟩ i
    have := congrArg (toPolyGerm (⟨s, hs⟩ : V')) (h i)
    rwa [toPolyGerm_shrink, toPolyGerm_shrink] at this

/-- A polynomial over `V` is determined by its images in the stalks at the points of `V`. -/
theorem toPolyGerm_ext {P Q : Poly V c} (h : ∀ s : V, toPolyGerm s P = toPolyGerm s Q) : P = Q := by
  refine fibre_ext fun s ↦ ?_
  obtain ⟨V', le, hs, e⟩ := (toPolyGerm_eq_iff (P := fun _ : Unit ↦ P) (Q := fun _ ↦ Q)).mp
    fun _ ↦ h s
  have := congrArg (fibre (⟨s, hs⟩ : V')) (e ())
  rwa [fibre_shrink, fibre_shrink] at this

/-- **The stalk is the direct limit.** Homomorphisms from the rings `Poly V c`, for all open
neighborhoods `V` of `s`, to a ring `R` that are compatible with the restrictions are induced by
exactly one homomorphism from the stalk at `s` to `R`. -/
theorem existsUnique_polyGerm_lift {R : Type*} [Semiring R] (s : E)
    (f : ∀ V : Opens E, s ∈ V → Poly V c →+* R)
    (compat : ∀ (V V' : Opens E) (le : V' ≤ V) (hs : s ∈ V'),
      (f V' hs).comp (shrink le) = f V (le hs)) :
    ∃! g : PolyGerm s c →+* R,
      ∀ (V : Opens E) (hs : s ∈ V), g.comp (toPolyGerm ⟨s, hs⟩) = f V hs := by
  have lift (p : PolyGerm s c) : ∃ (V : Opens E) (hs : s ∈ V) (P : Poly V c),
      toPolyGerm (⟨s, hs⟩ : V) P = p := by
    obtain ⟨V, -, hs, P, hP⟩ := exists_toPolyGerm_eq_single (⟨s, trivial⟩ : (⊤ : Opens E)) p
    exact ⟨V, hs, P, hP⟩
  choose V hs P hP using lift
  -- the value on an element of the stalk does not depend on the representative
  have value (U : Opens E) (hU : s ∈ U) (Q : Poly U c) (p : PolyGerm s c)
      (h : toPolyGerm (⟨s, hU⟩ : U) Q = p) : f (V p) (hs p) (P p) = f U hU Q := by
    let W := V p ⊓ U
    have hW : s ∈ W := ⟨hs p, hU⟩
    have same : toPolyGerm (⟨s, hW⟩ : W) (shrink inf_le_left (P p)) =
        toPolyGerm (⟨s, hW⟩ : W) (shrink inf_le_right Q) := by
      rw [toPolyGerm_shrink, toPolyGerm_shrink]
      exact (hP p).trans h.symm
    obtain ⟨W', le, hW', e⟩ := (toPolyGerm_eq_iff (P := fun _ : Unit ↦ _) (Q := fun _ ↦ _)).mp
      fun _ ↦ same
    rw [← compat (V p) W inf_le_left hW, ← compat U W inf_le_right hW, ← compat W W' le hW']
    exact congrArg (f W' hW') (e ())
  have common (p q : PolyGerm s c) : ∃ (U : Opens E) (hU : s ∈ U) (Q₁ Q₂ : Poly U c),
      toPolyGerm (⟨s, hU⟩ : U) Q₁ = p ∧ toPolyGerm (⟨s, hU⟩ : U) Q₂ = q := by
    obtain ⟨U, -, hU, Q, hQ⟩ := exists_toPolyGerm_eq (⟨s, trivial⟩ : (⊤ : Opens E)) ![p, q]
    exact ⟨U, hU, Q 0, Q 1, hQ 0, hQ 1⟩
  let g : PolyGerm s c →+* R :=
    { toFun p := f (V p) (hs p) (P p)
      map_one' := (value ⊤ trivial 1 1 (map_one _)).trans (map_one _)
      map_zero' := (value ⊤ trivial 0 0 (map_zero _)).trans (map_zero _)
      map_mul' p q := by
        obtain ⟨U, hU, Q₁, Q₂, h₁, h₂⟩ := common p q
        rw [value U hU Q₁ p h₁, value U hU Q₂ q h₂, ← map_mul]
        exact value U hU (Q₁ * Q₂) _ (by rw [map_mul, h₁, h₂])
      map_add' p q := by
        obtain ⟨U, hU, Q₁, Q₂, h₁, h₂⟩ := common p q
        rw [value U hU Q₁ p h₁, value U hU Q₂ q h₂, ← map_add]
        exact value U hU (Q₁ + Q₂) _ (by rw [map_add, h₁, h₂]) }
  refine ⟨g, fun U hU ↦ RingHom.ext fun Q ↦ value U hU Q _ rfl, fun g' h ↦
    RingHom.ext fun p ↦ ?_⟩
  have := RingHom.congr_fun (h (V p) (hs p)) (P p)
  rwa [RingHom.comp_apply, hP p] at this

/-! ### The smooth germs as an algebra over the stalk -/

/-- The germ at the point `(s, y)` of the function on the tube that is defined by a polynomial whose
coefficients are germs at `s`. The coefficients are composed with the projection to the parameter
space, and the variables go to the coordinates of the normal space. -/
def valueGerm (s : E) (y : Coord c) : PolyGerm s c →+* SmoothGerm (s, y) :=
  MvPolynomial.eval₂Hom (germComp (q := Prod.fst) (p := (s, y)) (.of_contDiff contDiff_fst))
    fun i ↦ germAt (f := fun x ↦ x.2 i) (.of_contDiff (contDiff_pi.mp contDiff_snd i))

/-- The ring of the smooth germs at the point `(s, y)` of the tube is an algebra over the stalk at
`s` of the sheaf of polynomials. -/
instance polyGermAlgebra (s : E) (y : Coord c) : Algebra (PolyGerm s c) (SmoothGerm (s, y)) :=
  (valueGerm s y).toAlgebra

theorem algebraMap_polyGerm (s : E) (y : Coord c) :
    algebraMap (PolyGerm s c) (SmoothGerm (s, y)) = valueGerm s y := rfl

/-- The homomorphism `toGerm s y` from the polynomials over `V` to the smooth germs at `(s, y)` is
the composition of `toPolyGerm s` with `valueGerm s y`. -/
theorem valueGerm_comp_toPolyGerm (s : V) (y : Coord c) :
    (valueGerm (s : E) y).comp (toPolyGerm s) = toGerm s y := by
  have near := (isOpen_tube V c).mem_nhds (x := ((s : E), y)) s.2
  refine MvPolynomial.ringHom_ext (fun f ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, toPolyGerm, MvPolynomial.map_C, valueGerm, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
    refine (germAt_eq_iff (p := ((s : E), y)) (f := fun x ↦ extend f.1 x.1)
      (hf := (smoothNear_extend f s).comp (q := Prod.fst) (.of_contDiff contDiff_fst))
      (hg := smoothNear_value (C f) s y)).mpr ?_
    filter_upwards [near] with x hx
    exact (extend_of_mem _ hx).trans (value_C f hx).symm
  · rw [RingHom.comp_apply, toPolyGerm, MvPolynomial.map_X, valueGerm, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X]
    refine (germAt_eq_iff (hg := smoothNear_value (X i) s y)).mpr ?_
    filter_upwards [near] with x hx using (value_X i hx).symm

/-- The germ of the polynomial function of `P` is determined by the image of `P` in the stalk of the
sheaf of polynomials. -/
@[simp] theorem valueGerm_toPolyGerm (s : V) (y : Coord c) (P : Poly V c) :
    valueGerm (s : E) y (toPolyGerm s P) = toGerm s y P :=
  RingHom.congr_fun (valueGerm_comp_toPolyGerm s y) P

theorem map_valueGerm_toPolyGerm (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    (A.map (toPolyGerm s)).map (valueGerm (s : E) y) = A.map (toGerm s y) :=
  Matrix.ext fun a b ↦ valueGerm_toPolyGerm s y (A a b)

/-- An element of the stalk is determined by the germ at `(s, y)` of its polynomial function, for
every normal vector `y`. So `valueGerm s y` identifies the stalk with a subring of the ring of
smooth germs at `(s, y)`. -/
theorem valueGerm_injective (s : E) (y : Coord c) :
    Function.Injective (valueGerm s y : PolyGerm s c →+* SmoothGerm (s, y)) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
  obtain ⟨V, -, hs, P, rfl⟩ := exists_toPolyGerm_eq_single (⟨s, trivial⟩ : (⊤ : Opens E)) p
  have zero : ∀ᶠ x in 𝓝 (s, y), value P x = 0 :=
    (germAt_eq_iff (hf := smoothNear_value P ⟨s, hs⟩ y) (hg := .const 0)).mp
      ((valueGerm_toPolyGerm ⟨s, hs⟩ y P).symm.trans hp)
  rw [nhds_prod_eq, eventually_prod_iff] at zero
  obtain ⟨U, hU, W, hW, hUW⟩ := zero
  refine MvPolynomial.ext _ _ fun k ↦ ?_
  refine (coeff_toPolyGerm _ P k).trans (Eq.trans ?_ (map_zero (germOn (⟨s, hs⟩ : V))))
  refine germOn_eq_iff.mpr ?_
  filter_upwards [hU] with x hx h
  -- the polynomial in the fibre at `x` vanishes near `y`
  have fibre_zero : fibre (⟨x, h⟩ : V) P = 0 := by
    refine MvPolynomial.funext fun z ↦ congrFun (AnalyticOnNhd.eq_of_eventuallyEq
      (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℝ) _) (AnalyticOnNhd.eval_mvPolynomial _) (z₀ := y)
      ?_) z
    filter_upwards [hW] with z hz
    rw [← value_of_mem P (x := (x, z)) h, hUW hx hz, map_zero]
  simpa using congrArg (fun p ↦ p.coeff k) fibre_zero

/-! ### The stalks of the image and of the cokernel of a matrix -/

theorem toPolyGerm_mulVec (s : V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (v : Fin n → Poly V c) :
    (fun a ↦ toPolyGerm s ((A *ᵥ v) a)) = A.map (toPolyGerm s) *ᵥ fun b ↦ toPolyGerm s (v b) :=
  funext fun a ↦ RingHom.map_mulVec (toPolyGerm s) A v a

private theorem shrink_mulVec (le : V' ≤ V) (le' : V'' ≤ V') (A : Matrix (Fin m) (Fin n) (Poly V c))
    (v : Fin n → Poly V' c) (a : Fin m) :
    shrink le' ((A.map (shrink le) *ᵥ v) a) =
      (A.map (shrink (le'.trans le)) *ᵥ fun b ↦ shrink le' (v b)) a := by
  rw [← map_shrink_shrink le le']
  exact RingHom.map_mulVec (shrink le') _ v a

/-- The stalk at `s` of the image of the polynomial matrix `A`, a map of sheaves of free modules
over the polynomials: the image of the matrix of the germs of the coefficients. -/
def polyImageAt (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) :
    Submodule (PolyGerm (s : E) c) (Fin m → PolyGerm (s : E) c) :=
  LinearMap.range (A.map (toPolyGerm s)).mulVecLin

/-- The stalk of the image does not change under restriction of the parameters. -/
theorem polyImageAt_shrink (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V') :
    polyImageAt (A.map (shrink le)) s = polyImageAt A ⟨s, le s.2⟩ := by
  rw [polyImageAt, polyImageAt, map_toPolyGerm_shrink]

private theorem toPolyGerm_mem_polyImageAt {A : Matrix (Fin m) (Fin n) (Poly V c)} (s : V)
    {u : Fin m → Poly V c} (hu : u ∈ LinearMap.range A.mulVecLin) :
    (fun a ↦ toPolyGerm s (u a)) ∈ polyImageAt A s := by
  obtain ⟨w, rfl⟩ := hu
  exact ⟨fun b ↦ toPolyGerm s (w b), (toPolyGerm_mulVec s A w).symm⟩

/-- **The stalk of the image.** The stalk at `s` of the image of `A` consists of the classes of the
elements of the images of `A` over the polynomials on the open neighborhoods of `s`. -/
theorem mem_polyImageAt_iff {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V}
    {v : Fin m → PolyGerm (s : E) c} :
    v ∈ polyImageAt A s ↔ ∃ (V' : Opens E) (le : V' ≤ V) (hs : (s : E) ∈ V'),
      ∃ u ∈ LinearMap.range (A.map (shrink le)).mulVecLin,
        (fun a ↦ toPolyGerm (⟨s, hs⟩ : V') (u a)) = v := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨V', le, hs, w', hw⟩ := exists_toPolyGerm_eq s w
    refine ⟨V', le, hs, A.map (shrink le) *ᵥ w', ⟨w', rfl⟩, ?_⟩
    rw [toPolyGerm_mulVec, map_toPolyGerm_shrink, funext hw]
    rfl
  · rintro ⟨V', le, hs, u, hu, rfl⟩
    have := toPolyGerm_mem_polyImageAt (⟨s, hs⟩ : V') hu
    rwa [polyImageAt_shrink] at this

/-- **The stalk of the cokernel.** The class in the stalk of a vector over `V` belongs to the stalk
of the image of `A` if and only if the vector belongs to the image of `A` over an open neighborhood
of `s`. So two vectors over `V` have the same class in the quotient by `polyImageAt A s` if and only
if they have the same class in the cokernel of `A` over a neighborhood of `s`. By
`exists_toPolyGerm_eq` every element of the quotient comes from a neighborhood of `s`. -/
theorem toPolyGerm_mem_polyImageAt_iff {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V}
    {u : Fin m → Poly V c} :
    (fun a ↦ toPolyGerm s (u a)) ∈ polyImageAt A s ↔ ∃ (V' : Opens E) (le : V' ≤ V),
      (s : E) ∈ V' ∧ (fun a ↦ shrink le (u a)) ∈
        LinearMap.range (A.map (shrink le)).mulVecLin := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨V₁, le₁, h₁, w', hw'⟩ := exists_toPolyGerm_eq s w
    obtain rfl := funext hw'
    obtain ⟨V₂, le₂, h₂, e⟩ := (toPolyGerm_eq_iff (s := (⟨s, h₁⟩ : V₁))
      (P := A.map (shrink le₁) *ᵥ w') (Q := fun a ↦ shrink le₁ (u a))).mp fun a ↦ by
        rw [toPolyGerm_shrink, ← congrFun hw a]
        refine (congrFun (toPolyGerm_mulVec _ _ w') a).trans ?_
        rw [map_toPolyGerm_shrink]
        rfl
    refine ⟨V₂, le₂.trans le₁, h₂, fun b ↦ shrink le₂ (w' b), funext fun a ↦ ?_⟩
    rw [← shrink_shrink le₁ le₂, ← e a]
    exact (shrink_mulVec le₁ le₂ A w' a).symm
  · rintro ⟨V', le, hs, hu⟩
    have := toPolyGerm_mem_polyImageAt (⟨s, hs⟩ : V') hu
    simpa only [polyImageAt_shrink, toPolyGerm_shrink] using this

/-! ### Exactness on the stalks -/

namespace GradedComplex

/-- The complex is exact at all terms after `F₀` over the stalk at `s` of the sheaf of polynomials,
including injectivity of its last map. -/
def StalkExact (K : GradedComplex V c) (s : V) : Prop :=
  ∀ i, Function.Exact ((K.d (i + 1)).map (toPolyGerm s)).mulVec
    ((K.d i).map (toPolyGerm s)).mulVec

/-- A complex that is exact over the polynomials on all open subsets of `V` is exact over the stalks
at all points of `V`. -/
theorem PolynomialExact.stalkExact {K : GradedComplex V c} (h : K.PolynomialExact) (s : V) :
    K.StalkExact s := by
  intro i z
  constructor
  · intro hz
    obtain ⟨V₁, le₁, h₁, z', hz'⟩ := exists_toPolyGerm_eq s z
    obtain rfl := funext hz'
    -- a relation in the stalk holds on a neighborhood of `s`
    obtain ⟨V₂, le₂, h₂, zero⟩ := (toPolyGerm_eq_iff (s := (⟨s, h₁⟩ : V₁))
      (P := (K.d i).map (Resolution.shrink le₁) *ᵥ z') (Q := fun _ ↦ 0)).mp fun a ↦ by
        rw [map_zero]
        refine (congrFun (toPolyGerm_mulVec _ _ z') a).trans ?_
        rw [map_toPolyGerm_shrink]
        exact congrFun hz a
    obtain ⟨w, hw⟩ := (h V₂ (le₂.trans le₁) i fun b ↦ Resolution.shrink le₂ (z' b)).mp <|
      funext fun a ↦ (shrink_mulVec le₁ le₂ _ z' a).symm.trans ((zero a).trans (map_zero _))
    refine ⟨fun b ↦ toPolyGerm (⟨s, h₂⟩ : V₂) (w b), ?_⟩
    have push := toPolyGerm_mulVec (⟨s, h₂⟩ : V₂)
      ((K.d (i + 1)).map (Resolution.shrink (le₂.trans le₁))) w
    rw [hw, map_toPolyGerm_shrink] at push
    exact push.symm.trans (funext fun b ↦ toPolyGerm_shrink le₂ _ (z' b))
  · rintro ⟨w, rfl⟩
    have zero := congrArg (fun M ↦ M.map (toPolyGerm s))
      (mul_eq_zero_of_exact_mulVec (h V le_rfl i))
    simp only [Matrix.map_mul, map_toPolyGerm_shrink] at zero
    rw [Matrix.mulVec_mulVec, zero]
    simp

/-- **Exactness of a complex of sheaves of modules over the polynomials.** A graded complex is exact
over the polynomials on all open subsets of `V` if and only if it is exact over the stalks at all
points of `V`. Because the complex is graded, it suffices to solve in one weight at a time. In one
weight a solution over an open set is glued from the solutions near its points by a partition of
unity. -/
theorem polynomialExact_iff_stalkExact [FiniteDimensional ℝ E] {K : GradedComplex V c} :
    K.PolynomialExact ↔ ∀ s, K.StalkExact s := by
  have near := K.sheafExact_tfae.out 2 3
  refine ⟨PolynomialExact.stalkExact, fun h ↦ near.mp fun i ↦ ⟨?_, ?_⟩⟩
  · refine Matrix.ext fun a b ↦ toPolyGerm_ext fun s ↦ ?_
    have zero := congrFun (congrFun (mul_eq_zero_of_exact_mulVec (h s i)) a) b
    rw [← Matrix.map_mul] at zero
    exact zero.trans (map_zero _).symm
  · intro V' le z hz s hs
    have cycle : (K.d i).map (toPolyGerm (⟨s, le hs⟩ : V)) *ᵥ
        (fun b ↦ toPolyGerm (⟨s, hs⟩ : V') (z b)) = 0 := by
      have push := toPolyGerm_mulVec (⟨s, hs⟩ : V') ((K.d i).map (Resolution.shrink le)) z
      rw [hz, map_toPolyGerm_shrink] at push
      exact push.symm.trans (funext fun _ ↦ map_zero _)
    obtain ⟨w, hw⟩ := (h ⟨s, le hs⟩ i _).mp cycle
    obtain ⟨V₁, le₁, h₁, w', hw'⟩ := exists_toPolyGerm_eq (⟨s, hs⟩ : V') w
    obtain rfl := funext hw'
    obtain ⟨V₂, le₂, h₂, e⟩ := (toPolyGerm_eq_iff (s := (⟨s, h₁⟩ : V₁))
      (P := (K.d (i + 1)).map (Resolution.shrink (le₁.trans le)) *ᵥ w')
      (Q := fun b ↦ Resolution.shrink le₁ (z b))).mp fun b ↦ by
        rw [toPolyGerm_shrink, ← congrFun hw b]
        refine (congrFun (toPolyGerm_mulVec _ _ w') b).trans ?_
        rw [map_toPolyGerm_shrink]
    refine ⟨V₂, le₂.trans le₁, fun b ↦ Resolution.shrink le₂ (w' b), h₂, funext fun b ↦ ?_⟩
    rw [← shrink_shrink le₁ le₂, ← e b]
    exact (shrink_mulVec (le₁.trans le) le₂ _ w' b).symm

end GradedComplex

end Resolution
