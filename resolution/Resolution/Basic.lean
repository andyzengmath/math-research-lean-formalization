module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Homogeneous normal models and their complexes

The parameter manifold is represented by an open set `V` of a real normed space `E`, which is
finite-dimensional in the theorems of analysis, and the normal space by `Coord c = Fin c → ℝ`. A
point of the tube is a pair `(s, y)`.

* `SmoothNear f p` says that `f` is smooth on a neighborhood of `p`, and `SmoothGerm p` is the ring
  of the germs at `p` of such real functions. For a pair of matrices of functions, `ExactNear` is
  exactness on germs at `p`, and `GenericExact` is exactness at the points of a set dense near `p`.
* `smoothOn V` is the ring of smooth real functions on `V`, and `Poly V c` is the polynomial ring
  over it in `c` normal variables.
* `fibre s` evaluates the coefficients at `s`; `toGerm s y` sends a polynomial to the germ at
  `(s, y)` of the function it defines on `V × Coord c`.
* `Homogeneous`, `HReal` and `GradedComplex` express weighted homogeneity, the constant realized
  Hilbert function hypothesis (H-real), and finite complexes of graded free modules.
* `imageAt A s y` is the stalk at `(s, y)` of the image of `A` over the smooth functions, and
  `comparison A s y` is the natural map from the smooth germs tensored with the image of `A` over
  the polynomials to the vectors of smooth germs.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix TensorProduct

namespace Resolution

/-- The normal space with coordinates `y₁, …, y_c`. -/
abbrev Coord (c : ℕ) : Type := Fin c → ℝ

/-! ### Functions that are smooth near a point -/

section SmoothNear

variable {X Y F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : X → F} {p : X}

/-- `f` is smooth on some neighborhood of `p`. -/
def SmoothNear (f : X → F) (p : X) : Prop :=
  ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x

namespace SmoothNear

theorem contDiffAt (h : SmoothNear f p) : ContDiffAt ℝ ∞ f p := h.self_of_nhds

theorem differentiableAt (h : SmoothNear f p) : DifferentiableAt ℝ f p :=
  h.contDiffAt.differentiableAt (by simp)

theorem of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f p :=
  .of_forall fun _ ↦ h.contDiffAt

theorem of_contDiffOn {U : Set X} (h : ContDiffOn ℝ ∞ f U) (op : IsOpen U) (hp : p ∈ U) :
    SmoothNear f p :=
  (op.eventually_mem hp).mono fun _ hx ↦ h.contDiffAt (op.mem_nhds hx)

theorem exists_isOpen (h : SmoothNear f p) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  obtain ⟨U, sub, op, hp⟩ := mem_nhds_iff.mp h
  exact ⟨U, op, hp, fun x hx ↦ (sub hx).contDiffWithinAt⟩

theorem eventually (h : SmoothNear f p) : ∀ᶠ x in 𝓝 p, SmoothNear f x :=
  eventually_eventually_nhds.mpr h

theorem congr (h : SmoothNear f p) (e : g =ᶠ[𝓝 p] f) : SmoothNear g p := by
  filter_upwards [h, e.eventuallyEq_nhds] with x hx ex
  exact hx.congr_of_eventuallyEq ex

theorem const (a : F) : SmoothNear (fun _ : X ↦ a) p := of_contDiff contDiff_const

theorem add (hf : SmoothNear f p) (hg : SmoothNear g p) : SmoothNear (fun x ↦ f x + g x) p := by
  filter_upwards [hf, hg] with x a b using a.add b

theorem sub (hf : SmoothNear f p) (hg : SmoothNear g p) : SmoothNear (fun x ↦ f x - g x) p := by
  filter_upwards [hf, hg] with x a b using a.sub b

theorem neg (hf : SmoothNear f p) : SmoothNear (fun x ↦ -f x) p := by
  filter_upwards [hf] with x a using a.neg

theorem smul {a : X → ℝ} (ha : SmoothNear a p) (hf : SmoothNear f p) :
    SmoothNear (fun x ↦ a x • f x) p := by
  filter_upwards [ha, hf] with x u v using u.smul v

theorem mul {a b : X → ℝ} (ha : SmoothNear a p) (hb : SmoothNear b p) :
    SmoothNear (fun x ↦ a x * b x) p := by
  filter_upwards [ha, hb] with x u v using u.mul v

theorem inv {a : X → ℝ} (ha : SmoothNear a p) (ne : a p ≠ 0) : SmoothNear (fun x ↦ (a x)⁻¹) p := by
  filter_upwards [ha, ha.contDiffAt.continuousAt.eventually_ne ne] with x u v using u.inv v

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → F} (h : ∀ i ∈ s, SmoothNear (f i) p) :
    SmoothNear (fun x ↦ ∑ i ∈ s, f i x) p := by
  have all : ∀ᶠ x in 𝓝 p, ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x := (Finset.eventually_all s).mpr h
  filter_upwards [all] with x hx using ContDiffAt.sum hx

theorem prod {ι : Type*} {s : Finset ι} {f : ι → X → ℝ} (h : ∀ i ∈ s, SmoothNear (f i) p) :
    SmoothNear (fun x ↦ ∏ i ∈ s, f i x) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem comp {f : Y → F} {q : X → Y} (hf : SmoothNear f (q p)) (hq : SmoothNear q p) :
    SmoothNear (fun x ↦ f (q x)) p := by
  filter_upwards [hq, hq.contDiffAt.continuousAt.eventually hf] with x a b using b.comp x a

theorem pi_iff {ι : Type} [Fintype ι] {f : X → ι → ℝ} :
    SmoothNear f p ↔ ∀ i, SmoothNear (fun x ↦ f x i) p := by
  simp only [SmoothNear, ← eventually_all, contDiffAt_pi]

theorem prodMk {h : X → G} (hf : SmoothNear f p) (hh : SmoothNear h p) :
    SmoothNear (fun x ↦ (f x, h x)) p := by
  filter_upwards [hf, hh] with x a b using a.prodMk b

theorem clm_apply {S : X → F →L[ℝ] G} {v : X → F} (hS : SmoothNear S p) (hv : SmoothNear v p) :
    SmoothNear (fun x ↦ S x (v x)) p := by
  filter_upwards [hS, hv] with x a b using ContDiffAt.clm_apply a b

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem fderiv_apply {v : X → X} (hf : SmoothNear f p) (hv : SmoothNear v p) :
    SmoothNear (fun x ↦ fderiv ℝ f x (v x)) p := by
  filter_upwards [hf, hv] with x a b using (a.fderiv_right (m := ∞) (by simp)).clm_apply b

protected theorem fderiv (hf : SmoothNear f p) : SmoothNear (fderiv ℝ f) p := by
  filter_upwards [hf] with x a using a.fderiv_right (m := ∞) (by simp)

end SmoothNear

/-- The germs at `p` of real functions smooth near `p`, as a subring of all germs. -/
def smoothGerms (p : X) : Subring (Germ (𝓝 p) ℝ) where
  carrier := {g | ∃ f : X → ℝ, SmoothNear f p ∧ (f : Germ (𝓝 p) ℝ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun x ↦ f x * g x, hf.mul hg, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, .const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun x ↦ f x + g x, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, .const 0, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun x ↦ -f x, hf.neg, rfl⟩

/-- The stalk at `p` of the sheaf of smooth real functions. -/
abbrev SmoothGerm (p : X) : Type := smoothGerms p

/-- The germ of a function smooth near `p`. -/
def germAt {f : X → ℝ} (h : SmoothNear f p) : SmoothGerm p := ⟨(f : Germ (𝓝 p) ℝ), f, h, rfl⟩

theorem germAt_eq_iff {f g : X → ℝ} {hf : SmoothNear f p} {hg : SmoothNear g p} :
    germAt hf = germAt hg ↔ f =ᶠ[𝓝 p] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

theorem exists_germAt (g : SmoothGerm p) : ∃ (f : X → ℝ) (h : SmoothNear f p), germAt h = g := by
  obtain ⟨_, f, h, rfl⟩ := g
  exact ⟨f, h, rfl⟩

/-- A sum of germs of smooth functions is the germ of the sum. -/
theorem sum_germAt {ι : Type} {f : ι → X → ℝ} (hf : ∀ i, SmoothNear (f i) p) (s : Finset ι) :
    ∑ i ∈ s, germAt (hf i) = germAt (SmoothNear.sum (s := s) fun i _ ↦ hf i) := by
  refine Subtype.ext ((map_sum (smoothGerms p).subtype _ _).trans ?_)
  exact (map_sum (Germ.coeAddHom (𝓝 p)) f s).symm.trans (congrArg _ (Finset.sum_fn _ _))

/-- A combination of germs of maps with smooth coefficients is the germ of the combination. -/
theorem sum_germAt_smul {ι : Type} [Fintype ι] {a : ι → X → ℝ} (ha : ∀ i, SmoothNear (a i) p)
    (Y : ι → X → F) :
    ∑ i, germAt (ha i) • (Y i : Germ (𝓝 p) F) =
      ((fun x ↦ ∑ i, a i x • Y i x : X → F) : Germ (𝓝 p) F) :=
  (map_sum (Germ.coeAddHom (𝓝 p)) (fun i x ↦ a i x • Y i x) Finset.univ).symm.trans
    (congrArg _ (Finset.sum_fn _ _))

/-- Exactness of `M₂` followed by `M₁` on germs at `p` of smooth vector functions, stated with
representatives. The composite is not assumed to vanish. -/
def ExactNear {a b e : ℕ} (M₁ : X → Matrix (Fin a) (Fin b) ℝ) (M₂ : X → Matrix (Fin b) (Fin e) ℝ)
    (p : X) : Prop :=
  ∀ z : X → Fin b → ℝ, SmoothNear z p → (∀ᶠ x in 𝓝 p, M₁ x *ᵥ z x = 0) →
    ∃ w : X → Fin e → ℝ, SmoothNear w p ∧ ∀ᶠ x in 𝓝 p, M₂ x *ᵥ w x = z x

/-- Pointwise exactness of `M₂ x` followed by `M₁ x` on a set of points dense near `p`. The
composite is not assumed to vanish. -/
def GenericExact {a b e : ℕ} (M₁ : X → Matrix (Fin a) (Fin b) ℝ)
    (M₂ : X → Matrix (Fin b) (Fin e) ℝ) (p : X) : Prop :=
  ∀ᶠ x in 𝓝 p, ∃ᶠ x' in 𝓝 x, ∀ v, M₁ x' *ᵥ v = 0 → ∃ u, M₂ x' *ᵥ u = v

/-- Every entry of a matrix of functions is smooth near `p`. -/
def SmoothMatrix {m n : Type} (M : X → Matrix m n ℝ) (p : X) : Prop :=
  ∀ i j, SmoothNear (fun x ↦ M x i j) p

end SmoothNear

/-! ### Polynomials with smooth coefficients -/

section Coefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The algebra of smooth real functions on the open set `V`. -/
def smoothOn (V : Opens E) : Subalgebra ℝ (V → ℝ) where
  carrier := {f | ∃ g : E → ℝ, ContDiffOn ℝ ∞ g V ∧ ∀ x : V, g x = f x}
  mul_mem' := by
    rintro _ _ ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    exact ⟨fun x ↦ f x * g x, hf.mul hg, fun x ↦ by simp [ef, eg]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    exact ⟨fun x ↦ f x + g x, hf.add hg, fun x ↦ by simp [ef, eg]⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, contDiffOn_const, fun _ ↦ rfl⟩

/-- Polynomials in the `c` normal variables whose coefficients are smooth functions on `V`. -/
abbrev Poly (V : Opens E) (c : ℕ) : Type := MvPolynomial (Fin c) (smoothOn V)

variable {V V' : Opens E} {c m n : ℕ}

/-- Evaluation of a smooth function at a point of `V`. -/
def evalAt (s : V) : smoothOn V →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : V ↦ ℝ) s).comp (smoothOn V).val

@[simp] theorem evalAt_apply (s : V) (f : smoothOn V) : evalAt s f = f.1 s := rfl

/-- Restriction of smooth functions to a smaller open set. -/
def restrict (le : V' ≤ V) : smoothOn V →ₐ[ℝ] smoothOn V' where
  toFun f := ⟨fun x ↦ f.1 ⟨x, le x.2⟩, by
    obtain ⟨g, hg, e⟩ := f.2
    exact ⟨g, hg.mono le, fun x ↦ e ⟨x, le x.2⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem restrict_apply (le : V' ≤ V) (f : smoothOn V) (x : V') :
    (restrict le f).1 x = f.1 ⟨x, le x.2⟩ := rfl

/-- A smooth function without zeros is invertible in the ring of smooth functions. -/
theorem isUnit_smoothOn {f : smoothOn V} (h : ∀ s : V, f.1 s ≠ 0) : IsUnit f := by
  obtain ⟨g, hg, e⟩ := f.2
  have ne : ∀ x ∈ V, g x ≠ 0 := fun x hx ↦ by simpa only [← e] using h ⟨x, hx⟩
  let inverse : smoothOn V := ⟨fun s ↦ (f.1 s)⁻¹, fun x ↦ (g x)⁻¹, hg.inv ne,
    fun s ↦ congrArg (·⁻¹) (e s)⟩
  exact .of_mul_eq_one inverse (Subtype.ext (funext fun s ↦ mul_inv_cancel₀ (h s)))

/-- The fibre at `s` of a polynomial with smooth coefficients. -/
def fibre (s : V) : Poly V c →+* MvPolynomial (Fin c) ℝ :=
  MvPolynomial.map (evalAt s : smoothOn V →+* ℝ)

/-- Restriction of polynomials with smooth coefficients to a smaller parameter set. -/
def shrink (le : V' ≤ V) : Poly V c →+* Poly V' c :=
  MvPolynomial.map (restrict le : smoothOn V →+* smoothOn V')

@[simp] theorem coeff_fibre (s : V) (P : Poly V c) (k : Fin c →₀ ℕ) :
    (fibre s P).coeff k = (P.coeff k).1 s := coeff_map _ _ _

@[simp] theorem coeff_shrink (le : V' ≤ V) (P : Poly V c) (k : Fin c →₀ ℕ) :
    (shrink le P).coeff k = restrict le (P.coeff k) := coeff_map _ _ _

@[simp] theorem fibre_shrink (le : V' ≤ V) (s : V') (P : Poly V c) :
    fibre s (shrink le P) = fibre (⟨s.1, le s.2⟩ : V) P := by
  ext k
  simp

open scoped Classical in
/-- The function on the tube defined by a polynomial with smooth coefficients, extended by zero
to the points whose parameter lies outside `V`. -/
def value (P : Poly V c) (x : E × Coord c) : ℝ :=
  if h : x.1 ∈ V then eval x.2 (fibre ⟨x.1, h⟩ P) else 0

theorem value_of_mem (P : Poly V c) {x : E × Coord c} (h : x.1 ∈ V) :
    value P x = eval x.2 (fibre ⟨x.1, h⟩ P) := dite_eq_left h

/-- The function defined by a polynomial of degree zero is its coefficient. -/
theorem value_C (f : smoothOn V) {x : E × Coord c} (h : x.1 ∈ V) :
    value (C f : Poly V c) x = f.1 ⟨x.1, h⟩ := by
  simp [value_of_mem _ h, fibre]

/-- A vertical vector is the combination of the standard vertical vectors with its components. -/
theorem vertical_eq_sum (w : Coord c) :
    ((0, w) : E × Coord c) = ∑ i, w i • ((0, Pi.single i 1) : E × Coord c) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simpa [Prod.snd_sum] using pi_eq_sum_univ' w

/-- The derivative of a normal coordinate in the direction `v` is the component of `v`. -/
theorem fderiv_coordinate (i : Fin c) (x v : E × Coord c) :
    fderiv ℝ (fun z : E × Coord c ↦ z.2 i) x v = v.2 i :=
  DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ E (Coord c))).fderiv v

omit [NormedSpace ℝ E] in
theorem isOpen_tube (V : Opens E) (c : ℕ) : IsOpen {x : E × Coord c | x.1 ∈ V} :=
  V.isOpen.preimage continuous_fst

omit [NormedSpace ℝ E] in
/-- A property that holds near the point `(s₀, 0)` holds on a tube around this point. -/
theorem exists_tube_of_eventually {s₀ : E} {p : E × Coord c → Prop}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), p x) :
    ∃ (V : Opens E) (ε : ℝ), s₀ ∈ V ∧ 0 < ε ∧ ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, p x := by
  obtain ⟨V, W, oV, hs, oW, h0, sub⟩ := mem_nhds_prod_iff'.mp h
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp oW 0 h0
  exact ⟨⟨V, oV⟩, ε, hs, pos, fun x hx ↦ sub ⟨hx.1, ball hx.2⟩⟩

theorem contDiffOn_value (P : Poly V c) :
    ContDiffOn ℝ ∞ (value P) {x : E × Coord c | x.1 ∈ V} := by
  choose g hg eg using fun k ↦ show ∃ g : E → ℝ, ContDiffOn ℝ ∞ g V ∧
    ∀ x : V, g x = (P.coeff k).1 x from (P.coeff k).2
  have smooth : ContDiffOn ℝ ∞
      (fun x : E × Coord c ↦ ∑ k ∈ P.support, g k x.1 * ∏ i, x.2 i ^ k i)
      {x : E × Coord c | x.1 ∈ V} := by
    refine ContDiffOn.sum fun k _ ↦ ((hg k).comp contDiff_fst.contDiffOn fun x hx ↦ hx).mul ?_
    exact (contDiff_prod fun i _ ↦ (contDiff_pi.mp contDiff_snd i).pow (k i)).contDiffOn
  refine smooth.congr fun x hx ↦ ?_
  rw [value_of_mem P hx, fibre, eval_map, eval₂_eq']
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (eg k ⟨x.1, hx⟩).symm

theorem smoothNear_value (P : Poly V c) (s : V) (y : Coord c) :
    SmoothNear (value P) ((s : E), y) :=
  .of_contDiffOn (contDiffOn_value P) (isOpen_tube V c) s.2

/-- The germ at `(s, y)` of the function defined by a polynomial with smooth coefficients. -/
def toGerm (s : V) (y : Coord c) : Poly V c →+* SmoothGerm ((s : E), y) where
  toFun P := germAt (smoothNear_value P s y)
  map_one' := germAt_eq_iff (hg := .const 1) |>.mpr <| by
    filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx
    rw [value_of_mem _ hx, map_one, map_one]
  map_mul' P Q := germAt_eq_iff
    (hg := (smoothNear_value P s y).mul (smoothNear_value Q s y)) |>.mpr <| by
    filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx
    simp only [value_of_mem _ hx, map_mul]
  map_zero' := germAt_eq_iff (hg := .const 0) |>.mpr <| by
    filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx
    rw [value_of_mem _ hx, map_zero, map_zero]
  map_add' P Q := germAt_eq_iff
    (hg := (smoothNear_value P s y).add (smoothNear_value Q s y)) |>.mpr <| by
    filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx
    simp only [value_of_mem _ hx, map_add]

theorem toGerm_apply (s : V) (y : Coord c) (P : Poly V c) :
    toGerm s y P = germAt (smoothNear_value P s y) := rfl

/-! ### Weights, the realized Hilbert function and complexes -/

/-- A polynomial matrix has degree zero when the target frame has weights `w₀` and the source
frame has weights `w₁`: its `(a, b)` entry is homogeneous of degree `w₁ b - w₀ a`, and vanishes
when this number is negative. -/
def Homogeneous {R : Type} [CommSemiring R] (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)) : Prop :=
  ∀ a b k, (A a b).coeff k ≠ 0 → (k.degree : ℤ) = w₁ b - w₀ a

/-- The vectors of total weight `D` in the graded free module with frame weights `w`. -/
def piece (c : ℕ) (w : Fin n → ℤ) (D : ℤ) : Submodule ℝ (Fin n → MvPolynomial (Fin c) ℝ) where
  carrier := {v | ∀ b k, (v b).coeff k ≠ 0 → (k.degree : ℤ) = D - w b}
  add_mem' {u v} hu hv b k h := by
    by_cases hub : (u b).coeff k = 0
    · exact hv b k fun hvb ↦ h (by simp [hub, hvb])
    · exact hu b k hub
  zero_mem' b k h := absurd (by simp) h
  smul_mem' r v hv b k h := hv b k fun e ↦ h (by simp [e])

/-- The dimension of the image of the vectors of weight `D` under a real polynomial matrix. For a
homogeneous matrix this image is the weight-`D` part of the image. -/
def hilbert (w₁ : Fin n → ℤ) (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ))
    (D : ℤ) : ℕ :=
  Module.finrank ℝ ((piece c w₁ D).map (A.mulVecLin.restrictScalars ℝ))

/-- The constant realized Hilbert function hypothesis (H-real) on `V`. -/
def HReal (w₁ : Fin n → ℤ) (A : Matrix (Fin m) (Fin n) (Poly V c)) : Prop :=
  ∀ (D : ℤ) (s s' : V), hilbert w₁ (A.map (fibre s)) D = hilbert w₁ (A.map (fibre s')) D

/-- A finite sequence `F₀ ← F₁ ← F₂ ← ⋯` of graded free modules of finite rank over `Poly V c` with
homogeneous matrices of degree zero, indexed from its target. It is not required that the products
of consecutive matrices vanish; this follows if the sequence is exact. -/
structure GradedComplex (V : Opens E) (c : ℕ) where
  /-- The rank of `Fᵢ`. -/
  rank : ℕ → ℕ
  /-- The weights of the frame of `Fᵢ`. -/
  weight : ∀ i, Fin (rank i) → ℤ
  /-- The matrix of `Fᵢ₊₁ → Fᵢ`. -/
  d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (Poly V c)
  homogeneous : ∀ i, Homogeneous (weight i) (weight (i + 1)) (d i)
  /-- The number of terms after `F₀`. -/
  length : ℕ
  rank_eq_zero : ∀ i, length < i → rank i = 0

namespace GradedComplex

/-- The first differential is `A` with the weights `w₀` and `w₁`, up to numbering of the frames. -/
def StartsWith (K : GradedComplex V c) (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) : Prop :=
  ∃ (e₀ : Fin m ≃ Fin (K.rank 0)) (e₁ : Fin n ≃ Fin (K.rank 1)),
    (∀ a, K.weight 0 (e₀ a) = w₀ a) ∧ (∀ b, K.weight 1 (e₁ b) = w₁ b) ∧
      ∀ a b, K.d 0 (e₀ a) (e₁ b) = A a b

/-- The complex of real polynomial modules over `s` is exact at every term after `F₀`. Since the
terms vanish beyond the length, the last differential is injective. -/
def FibreExact (K : GradedComplex V c) (s : V) : Prop :=
  ∀ i, Function.Exact ((K.d (i + 1)).map (fibre s)).mulVec ((K.d i).map (fibre s)).mulVec

/-- The complex over `Poly V' c` is exact at every term after `F₀`, for every open `V' ⊆ V`. -/
def PolynomialExact (K : GradedComplex V c) : Prop :=
  ∀ (V' : Opens E) (le : V' ≤ V) (i : ℕ),
    Function.Exact ((K.d (i + 1)).map (shrink le)).mulVec ((K.d i).map (shrink le)).mulVec

/-- The complex of smooth germs at `(s, y)` is exact at every term after `F₀`. -/
def SmoothExact (K : GradedComplex V c) (s : V) (y : Coord c) : Prop :=
  ∀ i, Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec

end GradedComplex

/-! ### The smooth image and the comparison with the polynomial image -/

/-- The stalk at `(s, y)` of the image of `A` over smooth functions. -/
def imageAt (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    Submodule (SmoothGerm ((s : E), y)) (Fin m → SmoothGerm ((s : E), y)) :=
  LinearMap.range (A.map (toGerm s y)).mulVecLin

/-- Smooth germs at `(s, y)` as an algebra over the polynomials with smooth coefficients. -/
abbrev germAlgebra (s : V) (y : Coord c) :
    Algebra (Poly V c) (SmoothGerm ((s : E), y)) := (toGerm s y).toAlgebra

/-- The natural map from the polynomial image of `A` to the vectors of smooth germs at `(s, y)`. -/
def imageToGerm (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    letI := germAlgebra s y
    LinearMap.range A.mulVecLin →ₗ[Poly V c] (Fin m → SmoothGerm ((s : E), y)) :=
  letI := germAlgebra s y
  { toFun v a := toGerm s y (v.1 a)
    map_add' u v := by
      ext a : 1
      simp
    map_smul' r v := by
      ext a : 1
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }

/-- The natural map from smooth germs tensored with the polynomial image of `A` to vectors of
smooth germs at `(s, y)`. -/
def comparison (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    letI := germAlgebra s y
    SmoothGerm ((s : E), y) ⊗[Poly V c] LinearMap.range A.mulVecLin →ₗ[SmoothGerm ((s : E), y)]
      (Fin m → SmoothGerm ((s : E), y)) :=
  letI := germAlgebra s y
  (imageToGerm A s y).liftBaseChange _

/-- The stalk of the smooth image has projective dimension at most `d`. -/
def ProjectiveDimensionLE (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) (d : ℕ) :
    Prop :=
  CategoryTheory.HasProjectiveDimensionLE
    (ModuleCat.of (SmoothGerm ((s : E), y)) (imageAt A s y)) d

end Coefficients

end Resolution
