module

public import Resolution.Analysis.Annular
public import Resolution.Analysis.Completion
public import Resolution.Analysis.Correction
public import Resolution.Analysis.Gluing
public import Resolution.Perfection.Basic

/-!
# The normal Taylor map and the relative Borel lemma

Let `V` be an open set of parameters, and let `O` be an open subset of `E × Coord c` that contains
the points `(s, 0)` with `s ∈ V`. The main example is a tube `V × W` around the zero section, where
`W` is a ball around the origin of the normal space.

* `normallyFlat` is the ideal of the smooth functions on `O` whose derivatives of all orders in the
  normal variables vanish at the points `(s, 0)` with `s ∈ V`. Then all other derivatives vanish at
  these points as well (`mem_normallyFlat_iff_flatAlong`).
* `taylor` is the normal Taylor map. It is a homomorphism of algebras from the smooth functions on
  `O` to the formal power series in the normal variables whose coefficients are smooth functions on
  `V`. The coefficient of `y ^ k` at `s` is the partial derivative of order `k` in the normal
  variables at `(s, 0)`, divided by `k!` (`coeff_taylor`). The function defined by a polynomial is
  sent to this polynomial (`taylor_toSmooth`).
* If `O` contains no other points of the zero section, then the normal Taylor map is surjective over
  the whole of `V`. This is the relative Borel lemma (`taylor_surjective`). So the smooth functions
  on `O` modulo the normally flat ones are the formal power series (`taylorEquiv`, and
  `taylorEquivTube` for a tube `V × W`). `taylorSlotsEquiv` is the version for the vectors in a free
  module with weights.
* `GradedComplex.SheafExact` says that every homogeneous component of a graded complex is exact at
  all terms after `F₀` as a complex of sheaves of modules over the smooth functions on `V`. Then the
  complex is exact at these terms over the formal power series with coefficients in the smooth
  functions on `V` (`GradedComplex.SheafExact.exact_completion`). If `O` lies over `V`, then it is
  also exact at these terms over the smooth functions on `O` modulo the normally flat ones
  (`GradedComplex.SheafExact.mulVec_mem_normallyFlat_iff`).

This is Lemma 2.3 of the paper over a chart. The paper states the last part for graded locally free
modules on `V`. Here the terms of a `GradedComplex` are graded free modules, and
`GradedComplex.exact_completion_of_summands` treats complexes whose terms are graded direct summands
of graded free modules of finite rank. The theorem for graded locally free modules over a manifold
is `GradedSheaf.exact_completion_of_complex` in `Resolution/Analysis/GradedBundles.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix
open Submersion (Smooth)
open Submersion.Division (FlatAlong)
open Submersion.Formal (Regular Series axis base jet joint)

namespace Resolution

/-! ### The Taylor series of a function of the normal variables -/

section Series

variable {c : ℕ} {f g : Coord c → ℝ}

/-- The Taylor series at the origin of a function of the normal variables. The coefficient of
`y ^ k` is the partial derivative of order `k` at the origin, divided by `k!`. The partial
derivative is written as the value of the iterated derivative on coordinate vectors, of which the
`i`-th one occurs `k i` times. For a smooth function their order does not matter, see
`coeff_taylorSeries`. -/
def taylorSeries (f : Coord c → ℝ) : MvPowerSeries (Fin c) ℝ := fun k ↦
  iteratedFDeriv ℝ k.toMultiset.toList.length f 0
    (fun j ↦ Pi.single (k.toMultiset.toList.get j) 1) / ∏ i, ((k i).factorial : ℝ)

/-- The iterated derivative of a smooth function in the directions `v 0, …, v (n - 1)` is the
iterated directional derivative. -/
private theorem taylor_iteratedFDeriv_apply {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Smooth X) {n : ℕ} (v : Fin n → X) (x : X) :
    iteratedFDeriv ℝ n f.val x v = (jet (List.ofFn v) f).val x := by
  induction n generalizing x with
  | zero => exact iteratedFDeriv_zero_apply _
  | succ n ih =>
    have diff := (Submersion.Formal.smooth f).differentiable_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) x
    have same : (fun y ↦ iteratedFDeriv ℝ n f.val y (Fin.tail v)) =
        (jet (List.ofFn (Fin.tail v)) f).val := funext fun y ↦ ih _ y
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply diff, same,
      List.ofFn_succ, jet, Submersion.Formal.jet_D]
    rfl

/-- The coordinate vectors of the package `submersion` are the usual ones. -/
private theorem taylor_axis {ι : Type} (i : ι → Fin c) :
    (fun j ↦ Pi.single (i j) 1 : ι → Coord c) = axis ∘ i :=
  funext fun j ↦ (Pi.basisFun_apply ℝ (Fin c) (i j)).symm

/-- The Taylor series of a globally smooth function is the one of the package `submersion`. -/
theorem taylorSeries_val (f : Smooth (Coord c)) : taylorSeries f.val = base c f := by
  funext k
  refine congrArg (· / ∏ i, ((k i).factorial : ℝ)) ?_
  rw [taylor_iteratedFDeriv_apply, taylor_axis, ← List.map_ofFn, List.ofFn_get]
  rfl

/-- The Taylor series depends only on the function near the origin. -/
theorem taylorSeries_congr (h : f =ᶠ[𝓝 0] g) : taylorSeries f = taylorSeries g := by
  funext k
  exact congrArg (fun D : Coord c [×k.toMultiset.toList.length]→L[ℝ] ℝ ↦ D _ / _)
    (h.iteratedFDeriv ℝ _).eq_of_nhds

/-- A function that is smooth near the origin agrees near it with a globally smooth function, which
has the same Taylor series. -/
private theorem taylor_exists_base (hf : SmoothNear f 0) :
    ∃ F : Smooth (Coord c), f =ᶠ[𝓝 0] F.val ∧ taylorSeries f = base c F := by
  obtain ⟨F, sF, eF⟩ := hf.exists_contDiff
  exact ⟨⟨F, sF⟩, eF.symm, (taylorSeries_congr eF.symm).trans (taylorSeries_val ⟨F, sF⟩)⟩

/-- **The coefficients of the Taylor series.** Let `f` be smooth near the origin, and let `k` count
how often each index occurs among `i 0, …, i (n - 1)`. Then the coefficient of `y ^ k` is the
partial derivative of `f` at the origin with respect to the variables with the indices
`i 0, …, i (n - 1)`, divided by `k!`. -/
theorem coeff_taylorSeries (hf : SmoothNear f 0) {n : ℕ} (i : Fin n → Fin c) {k : Fin c →₀ ℕ}
    (hk : ∑ j, Finsupp.single (i j) 1 = k) :
    MvPowerSeries.coeff k (taylorSeries f) =
      iteratedFDeriv ℝ n f 0 (fun j ↦ Pi.single (i j) 1) / ∏ a, ((k a).factorial : ℝ) := by
  obtain ⟨F, eF, series⟩ := taylor_exists_base hf
  -- the given indices are those in the definition of the Taylor series, in another order
  have perm : (List.ofFn i).Perm k.toMultiset.toList := by
    refine Multiset.coe_eq_coe.mp ?_
    rw [Multiset.coe_toList, ← hk, map_sum, ← Fin.univ_val_map,
      ← Multiset.sum_map_singleton (Finset.univ.val.map i), Multiset.map_map]
    exact Fintype.sum_congr _ _ fun j ↦ by simp
  rw [series, (eF.iteratedFDeriv ℝ n).eq_of_nhds, taylor_iteratedFDeriv_apply, taylor_axis,
    ← List.map_ofFn, Submersion.Formal.jet_perm (perm.map axis)]
  rfl

private theorem taylorSeries_add (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    taylorSeries (fun y ↦ f y + g y) = taylorSeries f + taylorSeries g := by
  obtain ⟨F, eF, sF⟩ := taylor_exists_base hf
  obtain ⟨G, eG, sG⟩ := taylor_exists_base hg
  rw [sF, sG, ← map_add, ← taylorSeries_val]
  exact taylorSeries_congr (eF.add eG)

private theorem taylorSeries_mul (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    taylorSeries (fun y ↦ f y * g y) = taylorSeries f * taylorSeries g := by
  obtain ⟨F, eF, sF⟩ := taylor_exists_base hf
  obtain ⟨G, eG, sG⟩ := taylor_exists_base hg
  rw [sF, sG, ← map_mul, ← taylorSeries_val]
  exact taylorSeries_congr (eF.mul eG)

private theorem taylorSeries_const (r : ℝ) :
    taylorSeries (fun _ : Coord c ↦ r) = MvPowerSeries.C r := by
  let F : Smooth (Coord c) := ⟨fun _ ↦ r, show ContDiff ℝ ∞ fun _ ↦ r from contDiff_const⟩
  exact (taylorSeries_val F).trans (Submersion.Formal.expand_scalar _ _ _ r fun _ ↦ rfl)

/-- The Taylor series of a function that is smooth near the origin vanishes if and only if all
derivatives of the function vanish at the origin. -/
theorem taylorSeries_eq_zero_iff (hf : SmoothNear f 0) :
    taylorSeries f = 0 ↔ ∀ n, iteratedFDeriv ℝ n f 0 = 0 := by
  obtain ⟨F, eF, series⟩ := taylor_exists_base hf
  rw [series, Submersion.Formal.base_zero_iff]
  simp only [fun n ↦ (eF.iteratedFDeriv ℝ n).eq_of_nhds]
  exact ⟨fun h ↦ h 0 rfl, fun h x hx ↦ by obtain rfl := hx; exact h⟩

end Series

/-! ### Normally flat functions -/

section Taylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c : ℕ}
  {O : Opens (E × Coord c)}

omit [NormedSpace ℝ E] in
/-- The extension by zero of a sum is the sum of the extensions. -/
private theorem taylor_extend_add (f g : O → ℝ) (s : E) :
    (fun y ↦ extend (f + g) (s, y)) = fun y ↦ extend f (s, y) + extend g (s, y) :=
  funext fun y ↦ by by_cases h : (s, y) ∈ O <;> simp [extend, h]

omit [NormedSpace ℝ E] in
/-- The extension by zero of a product is the product of the extensions. -/
private theorem taylor_extend_mul (f g : O → ℝ) (s : E) :
    (fun y ↦ extend (f * g) (s, y)) = fun y ↦ extend f (s, y) * extend g (s, y) :=
  funext fun y ↦ by by_cases h : (s, y) ∈ O <;> simp [extend, h]

/-- If `f` is a smooth function on `O` and `(s, 0) ∈ O`, then `y ↦ f (s, y)` is smooth near the
origin. -/
private theorem taylor_smoothNear (f : smoothOn O) {s : E} (h : (s, (0 : Coord c)) ∈ O) :
    SmoothNear (fun y : Coord c ↦ extend f.1 (s, y)) 0 :=
  (smoothNear_extend f ⟨_, h⟩).comp (q := fun y ↦ (s, y))
    (.of_contDiff (contDiff_const.prodMk contDiff_id))

variable (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)

/-- **Normally flat functions.** The ideal of the smooth functions `f` on `O` such that at every
point `(s, 0)` with `s ∈ V` the derivatives of all orders in the normal variables vanish. These are
the derivatives at the origin of the function `y ↦ f (s, y)`, and the derivative of order zero is
the value. -/
def normallyFlat : Ideal (smoothOn O) where
  carrier := {f | ∀ s ∈ V, ∀ n : ℕ, iteratedFDeriv ℝ n (fun y : Coord c ↦ extend f.1 (s, y)) 0 = 0}
  zero_mem' s _ n := by
    have zero : (fun y : Coord c ↦ extend (0 : smoothOn O).1 (s, y)) = 0 :=
      funext fun y ↦ by simp [extend]
    rw [zero, iteratedFDeriv_zero]
    rfl
  add_mem' {f g} hf hg s hs := by
    have sf := taylor_smoothNear f (hO s hs)
    have sg := taylor_smoothNear g (hO s hs)
    rw [← taylorSeries_eq_zero_iff (taylor_smoothNear (f + g) (hO s hs))]
    refine (congrArg taylorSeries (taylor_extend_add f.1 g.1 s)).trans ?_
    rw [taylorSeries_add sf sg, (taylorSeries_eq_zero_iff sf).mpr (hf s hs),
      (taylorSeries_eq_zero_iff sg).mpr (hg s hs), add_zero]
  smul_mem' g f hf s hs := by
    have sf := taylor_smoothNear f (hO s hs)
    have sg := taylor_smoothNear g (hO s hs)
    rw [← taylorSeries_eq_zero_iff (taylor_smoothNear (g • f) (hO s hs))]
    refine (congrArg taylorSeries (taylor_extend_mul g.1 f.1 s)).trans ?_
    rw [taylorSeries_mul sg sf, (taylorSeries_eq_zero_iff sf).mpr (hf s hs), mul_zero]

variable {hO} in
theorem mem_normallyFlat {f : smoothOn O} : f ∈ normallyFlat hO ↔
    ∀ s ∈ V, ∀ n : ℕ, iteratedFDeriv ℝ n (fun y : Coord c ↦ extend f.1 (s, y)) 0 = 0 := Iff.rfl

variable {hO} in
/-- A smooth function on `O` is normally flat if and only if it is normally flat near every point
`(s, 0)` with `s ∈ V`. -/
theorem mem_normallyFlat_iff_forall_near {f : smoothOn O} :
    f ∈ normallyFlat hO ↔ ∀ s ∈ V, NormallyFlatNear (extend f.1) (s, (0 : Coord c)) := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ (h s hs).self_of_nhds rfl⟩
  filter_upwards [(isOpen_tube V c).mem_nhds (x := (s, 0)) hs] with x hx _ using h x.1 hx

/-! ### The normal Taylor map -/

/-- Let `f` agree near the point `(s₀, 0)` with a globally smooth function `F`, in which the normal
variable is written first. Then the Taylor series of `f` in the normal variables at the nearby
points of the zero section are those of `F` in the package `submersion`. -/
theorem taylorSeries_eq_joint {f : E × Coord c → ℝ} {F : Smooth (Coord c × E)} {s₀ : E}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = f x) :
    ∀ᶠ s in 𝓝 s₀, taylorSeries (fun y ↦ f (s, y)) = joint c E F s := by
  filter_upwards [h.curry_nhds] with s hs
  rw [Submersion.Formal.joint_slice, ← taylorSeries_val]
  exact (taylorSeries_congr hs).symm

omit [NormedSpace ℝ E] in
/-- The Taylor series of a constant function on `O` is the constant. -/
private theorem taylor_extend_const (r : ℝ) {s : E} (h : (s, (0 : Coord c)) ∈ O) :
    taylorSeries (fun y : Coord c ↦ extend (fun _ : O ↦ r) (s, y)) = MvPowerSeries.C r := by
  refine (taylorSeries_congr ?_).trans (taylorSeries_const r)
  have line : Tendsto (fun y : Coord c ↦ (s, y)) (𝓝 0) (𝓝 (s, 0)) :=
    Continuous.tendsto (by fun_prop) _
  filter_upwards [line (O.isOpen.mem_nhds h)] with y hy using extend_of_mem _ hy

/-- Power series with smooth coefficients are determined by the values of the coefficients at the
points of `V`. -/
private theorem taylor_fibre_ext {P Q : MvPowerSeries (Fin c) (smoothOn V)}
    (h : ∀ s : V, MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) P =
      MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) Q) : P = Q :=
  MvPowerSeries.ext fun k ↦ Subtype.ext <| funext fun s ↦
    congrArg (MvPowerSeries.coeff k) (h s)

variable [FiniteDimensional ℝ E]

include hO in
/-- The coefficients of the Taylor series in the normal variables of a smooth function on `O` are
smooth functions of the parameter. -/
theorem contDiffOn_coeff_taylorSeries (f : smoothOn O) (k : Fin c →₀ ℕ) :
    ContDiffOn ℝ ∞
      (fun s ↦ MvPowerSeries.coeff k (taylorSeries fun y ↦ extend f.1 (s, y))) V := by
  intro s hs
  obtain ⟨F, hF⟩ := exists_smooth_swap (smoothNear_extend f ⟨_, hO s hs⟩)
  have smooth := (Submersion.Formal.joint_regular F Set.univ k).contDiffAt univ_mem (x := s)
  exact (smooth.congr_of_eventuallyEq
    ((taylorSeries_eq_joint hF).mono fun s h ↦ congrArg _ h)).contDiffWithinAt

/-- **The normal Taylor map.** It sends a smooth function `f` on `O` to the formal power series in
the normal variables whose coefficient of `y ^ k` is the smooth function on `V` with the following
value at `s`: the coefficient of `y ^ k` in the Taylor series of `y ↦ f (s, y)` at the origin. -/
def taylor : smoothOn O →ₐ[ℝ] MvPowerSeries (Fin c) (smoothOn V) where
  toFun f := fun k ↦
    ⟨fun s ↦ MvPowerSeries.coeff k (taylorSeries fun y ↦ extend f.1 (s, y)), _,
      contDiffOn_coeff_taylorSeries hO f k, fun _ ↦ rfl⟩
  map_one' := by
    refine taylor_fibre_ext fun s ↦ (taylor_extend_const 1 (hO s s.2)).trans ?_
    rw [map_one, map_one]
  map_mul' f g := by
    refine taylor_fibre_ext fun s ↦ Eq.trans ?_ (RingHom.map_mul _ _ _).symm
    exact (congrArg taylorSeries (taylor_extend_mul f.1 g.1 s)).trans
      (taylorSeries_mul (taylor_smoothNear f (hO s s.2)) (taylor_smoothNear g (hO s s.2)))
  map_zero' := by
    refine taylor_fibre_ext fun s ↦ (taylor_extend_const 0 (hO s s.2)).trans ?_
    rw [map_zero, map_zero]
  map_add' f g := by
    refine taylor_fibre_ext fun s ↦ Eq.trans ?_ (RingHom.map_add _ _ _).symm
    exact (congrArg taylorSeries (taylor_extend_add f.1 g.1 s)).trans
      (taylorSeries_add (taylor_smoothNear f (hO s s.2)) (taylor_smoothNear g (hO s s.2)))
  commutes' r := by
    refine taylor_fibre_ext fun s ↦ (taylor_extend_const r (hO s s.2)).trans ?_
    exact ((MvPowerSeries.mapAlgHom (evalAt s)).commutes r).symm

/-- The values at `s` of the coefficients of `taylor hO f` form the Taylor series at the origin of
the function `y ↦ f (s, y)`. -/
theorem map_evalAt_taylor (f : smoothOn O) (s : V) :
    MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) (taylor hO f) =
      taylorSeries fun y ↦ extend f.1 (s, y) := rfl

/-- **The coefficients of the normal Taylor map.** Let `k` count how often each index occurs among
`i 0, …, i (n - 1)`. The coefficient of `y ^ k` in the Taylor series of `f` is the function whose
value at `s` is the partial derivative of `f` at `(s, 0)` with respect to the normal variables with
the indices `i 0, …, i (n - 1)`, divided by `k!`. -/
theorem coeff_taylor (f : smoothOn O) (s : V) {n : ℕ} (i : Fin n → Fin c) {k : Fin c →₀ ℕ}
    (hk : ∑ j, Finsupp.single (i j) 1 = k) :
    (MvPowerSeries.coeff k (taylor hO f)).1 s =
      iteratedFDeriv ℝ n (fun y : Coord c ↦ extend f.1 (s, y)) 0 (fun j ↦ Pi.single (i j) 1) /
        ∏ a, ((k a).factorial : ℝ) :=
  coeff_taylorSeries (taylor_smoothNear f (hO s s.2)) i hk

/-- If a smooth function on `O` agrees at the points over `V` with the function defined by a
polynomial, then its Taylor series is this polynomial. -/
theorem taylor_eq_coe {f : smoothOn O} {P : Poly V c}
    (h : ∀ x : O, x.1.1 ∈ V → f.1 x = value P x) :
    taylor hO f = (P : MvPowerSeries (Fin c) (smoothOn V)) := by
  refine taylor_fibre_ext fun s ↦ ?_
  obtain ⟨F, hF⟩ := exists_smooth_swap (smoothNear_value P s 0)
  have near : ∀ᶠ x in 𝓝 ((s : E), (0 : Coord c)), F.val (x.2, x.1) = extend f.1 x := by
    filter_upwards [hF, O.isOpen.mem_nhds (hO s s.2), (isOpen_tube V c).mem_nhds s.2]
      with x h₁ h₂ h₃
    rw [h₁, extend_of_mem _ h₂, h ⟨x, h₂⟩ h₃]
  refine ((taylorSeries_eq_joint near).self_of_nhds.trans
    ((joint_eq_fibre hF).self_of_nhds s.2)).trans (MvPowerSeries.ext fun k ↦ ?_)
  rw [MvPowerSeries.coeff_map, coeff_coe, coeff_coe, fibre, coeff_map]

/-- The normal Taylor map sends the function defined by a polynomial to this polynomial. -/
@[simp] theorem taylor_toSmooth (hV : ∀ x ∈ O, x.1 ∈ V) (P : Poly V c) :
    taylor hO (toSmooth hV P) = (P : MvPowerSeries (Fin c) (smoothOn V)) :=
  taylor_eq_coe hO fun _ _ ↦ rfl

/-- The Taylor series of a smooth function on `O` vanishes if and only if the function is normally
flat. -/
theorem taylor_eq_zero_iff {f : smoothOn O} : taylor hO f = 0 ↔ f ∈ normallyFlat hO := by
  refine ⟨fun h s hs ↦ (taylorSeries_eq_zero_iff (taylor_smoothNear f (hO s hs))).mp ?_,
    fun h ↦ taylor_fibre_ext fun s ↦ ?_⟩
  · rw [← map_evalAt_taylor hO f ⟨s, hs⟩, h, map_zero]
  · rw [map_evalAt_taylor, map_zero]
    exact (taylorSeries_eq_zero_iff (taylor_smoothNear f (hO s s.2))).mpr (h s s.2)

/-- The kernel of the normal Taylor map is the ideal of the normally flat functions. -/
theorem ker_taylor : RingHom.ker (taylor hO : smoothOn O →+* MvPowerSeries (Fin c) (smoothOn V)) =
    normallyFlat hO :=
  Ideal.ext fun _ ↦ taylor_eq_zero_iff hO

/-! ### Derivatives in the directions of the parameters -/

include hO in
/-- Let `f` be a smooth function on `O`. Every `s ∈ V` lies in a set `U ⊆ V` such that the Taylor
series of `f` in the normal variables vanish over `U` if and only if all derivatives of `f` vanish
at the points of the zero section over `U`. -/
private theorem taylor_exists_flat_iff (f : smoothOn O) {s : E} (hs : s ∈ V) :
    ∃ U : Set E, s ∈ U ∧ U ⊆ V ∧
      ((∀ t ∈ U, taylorSeries (fun y ↦ extend f.1 (t, y)) = 0) ↔
        ∀ t ∈ U, ∀ n, iteratedFDeriv ℝ n (extend f.1) (t, (0 : Coord c)) = 0) := by
  obtain ⟨F, hF⟩ := exists_smooth_swap (smoothNear_extend f ⟨_, hO s hs⟩)
  have line : Tendsto (fun t : E ↦ (t, (0 : Coord c))) (𝓝 s) (𝓝 (s, 0)) :=
    Continuous.tendsto (by fun_prop) _
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp ((V.isOpen.eventually_mem hs).and
    ((taylorSeries_eq_joint hF).and (line.eventually hF.eventually_nhds)))
  refine ⟨U, mem, fun t ht ↦ (sub ht).1, ?_⟩
  have series : (∀ t ∈ U, taylorSeries (fun y ↦ extend f.1 (t, y)) = 0) ↔
      ∀ t ∈ U, joint c E F t = 0 := forall₂_congr fun t ht ↦ by rw [(sub ht).2.1]
  -- the derivatives of `F` vanish at the same points, although its variables are interchanged
  have swap (t) (ht : t ∈ U) (n : ℕ) :
      iteratedFDeriv ℝ n F.val ((0 : Coord c), t) = 0 ↔
        iteratedFDeriv ℝ n (extend f.1) (t, (0 : Coord c)) = 0 := by
    rw [← norm_eq_zero, ← norm_eq_zero (a := iteratedFDeriv ℝ n (extend f.1) _),
      ← (Filter.EventuallyEq.iteratedFDeriv ℝ (sub ht).2.2 n).eq_of_nhds]
    exact Eq.congr_left ((LinearIsometryEquiv.prodComm ℝ E
      (Coord c)).norm_iteratedFDeriv_comp_right F.val (t, 0) n).symm
  rw [series, Submersion.Formal.joint_zero_iff op]
  refine ⟨fun h t ht n ↦ (swap t ht n).mp (h _ ⟨⟨Set.mem_univ _, ht⟩, rfl⟩ n), ?_⟩
  rintro h ⟨_, t⟩ ⟨⟨-, ht⟩, rfl⟩ n
  exact (swap t ht n).mpr (h t ht n)

variable {hO} in
/-- A smooth function on `O` is normally flat if and only if all its derivatives, also those in the
directions of the parameters, vanish at the points `(s, 0)` with `s ∈ V`. -/
theorem mem_normallyFlat_iff_flatAlong {f : smoothOn O} :
    f ∈ normallyFlat hO ↔ FlatAlong {x : E × Coord c | x.1 ∈ V ∧ x.2 = 0} (extend f.1) := by
  have zero {s : E} (hs : s ∈ V) := taylorSeries_eq_zero_iff (taylor_smoothNear f (hO s hs))
  constructor
  · rintro h ⟨s, _⟩ ⟨hs, rfl⟩
    obtain ⟨U, mem, sub, iff⟩ := taylor_exists_flat_iff hO f hs
    exact iff.mp (fun t ht ↦ (zero (sub ht)).mpr (h t (sub ht))) s mem
  · intro h s hs
    obtain ⟨U, mem, sub, iff⟩ := taylor_exists_flat_iff hO f hs
    exact (zero hs).mp (iff.mpr (fun t ht ↦ h _ ⟨sub ht, rfl⟩) s mem)

/-- The values at `s` of the coefficients of the Taylor series depend only on the function near the
point `(s, 0)`. -/
private theorem taylor_congr {f g : smoothOn O} (s : V)
    (h : ∀ᶠ x in 𝓝 (⟨((s : E), 0), hO s s.2⟩ : O), f.1 x = g.1 x) :
    MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) (taylor hO f) =
      MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) (taylor hO g) := by
  refine taylorSeries_congr ?_
  have line : Tendsto (fun y : Coord c ↦ ((s : E), y)) (𝓝 0) (𝓝 ((s : E), 0)) :=
    Continuous.tendsto (by fun_prop) _
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [line h, line (O.isOpen.mem_nhds (hO s s.2))] with y hy mem
  exact (extend_of_mem _ mem).trans ((hy ⟨_, mem⟩ rfl).trans (extend_of_mem _ mem).symm)

end Taylor

/-! ### The relative Borel lemma -/

section Glue

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}

/-- Let `g i` be smooth functions on `U`, and let the open sets `W i` cover `U`. A partition of
unity gives a smooth function on `U` that is near every point `x` a linear combination of finitely
many `g i` with `x ∈ W i`. The coefficients are smooth functions whose sum is `1` near `x`. -/
private theorem taylor_exists_glue [FiniteDimensional ℝ X] {ι : Type} {W : ι → Set U}
    (hW : ∀ i, IsOpen (W i)) (cover : ∀ x, ∃ i, x ∈ W i) (g : ι → smoothOn U) :
    ∃ G : smoothOn U, ∀ x : U, ∃ (I : Finset ι) (ρ : ι → smoothOn U), (∀ i ∈ I, x ∈ W i) ∧
      (∀ᶠ z in 𝓝 x, (∑ i ∈ I, ρ i).1 z = 1) ∧
        ∀ᶠ z in 𝓝 x, G.1 z = (∑ i ∈ I, ρ i * g i).1 z := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) isClosed_univ W hW
    fun x _ ↦ Set.mem_iUnion.mpr (cover x)
  have smooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ fun x ↦ ∑ᶠ i, ρ i x • (g i).1 x :=
    ρ.contMDiff_finsum_smul (n := ⊤) fun i x _ ↦ mem_smoothOn_iff_contMDiff.mp (g i).2 x
  refine ⟨⟨_, mem_smoothOn_iff_contMDiff.mpr smooth⟩, fun x ↦ ⟨ρ.fintsupport x,
    fun i ↦ ⟨ρ i, mem_smoothOn_iff_contMDiff.mpr (ρ i).contMDiff⟩,
    fun i hi ↦ hρ i ((ρ.mem_fintsupport_iff x i).mp hi), ?_, ?_⟩⟩
  · filter_upwards [ρ.eventually_finsupport_subset x] with z hz
    exact (map_sum (evalAt z) _ _).trans (ρ.sum_finsupport' z (Set.mem_univ z) hz)
  · filter_upwards [ρ.eventually_finsupport_subset x] with z hz
    refine Eq.trans ?_ (map_sum (evalAt z) _ _).symm
    exact finsum_eq_sum_of_support_subset _ fun i hi ↦
      hz ((ρ.mem_finsupport z).mpr (left_ne_zero_of_smul hi))

/-- Let a homomorphism of rings send all `g i` to `b` and the sum of the `ρ i` to `1`. Then it sends
the sum of the products `ρ i * g i` to `b`. -/
private theorem taylor_map_combination {A B ι : Type} [CommRing A] [CommRing B] (T : A →+* B)
    {I : Finset ι} {ρ g : ι → A} {b : B} (hg : ∀ i ∈ I, T (g i) = b)
    (one : T (∑ i ∈ I, ρ i) = 1) : T (∑ i ∈ I, ρ i * g i) = b := by
  rw [map_sum] at one ⊢
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [map_mul, hg i hi], ← Finset.sum_mul, one, one_mul]

end Glue

section Borel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c l m n : ℕ} {O : Opens (E × Coord c)} (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)

/-- **The relative Borel lemma.** Let `O` contain the points `(s, 0)` with `s ∈ V` and no other
points of the zero section. Then every formal power series in the normal variables whose
coefficients are smooth functions on `V` is the Taylor series of a smooth function on `O`.

The condition on the other points of the zero section cannot be dropped: if `O` is the whole space
`E × Coord c`, then the coefficients of the Taylor series are the restrictions to `V` of smooth
functions on `E`. -/
theorem taylor_surjective (hV : ∀ s, (s, (0 : Coord c)) ∈ O → s ∈ V) :
    Function.Surjective (taylor hO) := by
  intro B
  let B' (s : E) : Series c := fun k ↦ extend (MvPowerSeries.coeff k B).1 s
  have regular : Regular (V : Set E) B' := fun k ↦ contDiffOn_extend (MvPowerSeries.coeff k B)
  -- near every point of `O` there is a smooth function with the given Taylor series
  have loc (x : O) : ∃ (W : Set O) (g : smoothOn O), IsOpen W ∧ x ∈ W ∧
      ∀ s : V, (⟨((s : E), 0), hO s s.2⟩ : O) ∈ W →
        MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) (taylor hO g) =
          MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ) B := by
    obtain ⟨⟨s₀, y⟩, hx⟩ := x
    by_cases hy : y = 0
    · obtain rfl := hy
      obtain ⟨F, hF⟩ := realize_at (V.isOpen.mem_nhds (hV s₀ hx)) regular
      obtain ⟨N, sub, op, mem⟩ := mem_nhds_iff.mp hF
      have smooth : ContDiff ℝ ∞ fun x : E × Coord c ↦ F.val (x.2, x.1) :=
        (Submersion.Formal.smooth F).comp (contDiff_snd.prodMk contDiff_fst)
      let g : smoothOn O := ⟨fun x ↦ F.val (x.1.2, x.1.1), _, smooth.contDiffOn, fun _ ↦ rfl⟩
      refine ⟨{x | x.1.1 ∈ N}, g, op.preimage (by fun_prop), mem, fun s hs ↦ ?_⟩
      have near : ∀ᶠ x in 𝓝 ((s : E), (0 : Coord c)), F.val (x.2, x.1) = extend g.1 x := by
        filter_upwards [O.isOpen.mem_nhds (hO s s.2)] with x hx using (extend_of_mem g.1 hx).symm
      refine (taylorSeries_eq_joint near).self_of_nhds.trans ((sub hs).trans ?_)
      exact funext fun k ↦ extend_coe _ s
    · exact ⟨{x | x.1.2 ≠ 0}, 0, isOpen_ne_fun (by fun_prop) (by fun_prop), hy,
        fun s hs ↦ absurd rfl hs⟩
  choose W g op mem series using loc
  -- a partition of unity glues these functions
  obtain ⟨G, hG⟩ := taylor_exists_glue op (fun x ↦ ⟨x, mem x⟩) g
  refine ⟨G, taylor_fibre_ext fun s ↦ ?_⟩
  obtain ⟨I, ρ, hI, one, sum⟩ := hG ⟨((s : E), 0), hO s s.2⟩
  let T : smoothOn O →+* MvPowerSeries (Fin c) ℝ :=
    (MvPowerSeries.map (evalAt s : smoothOn V →+* ℝ)).comp (taylor hO : smoothOn O →+* _)
  have total : T (∑ i ∈ I, ρ i) = 1 := (taylor_congr hO s one).trans T.map_one
  exact (taylor_congr hO s sum).trans
    (taylor_map_combination T (fun i hi ↦ series i s (hI i hi)) total)

/-! ### The Taylor isomorphism -/

/-- **The Taylor isomorphism.** Let `O` contain the points `(s, 0)` with `s ∈ V` and no other points
of the zero section. The smooth functions on `O` modulo the normally flat ones are isomorphic to the
formal power series in the normal variables whose coefficients are smooth functions on `V`. The
class of a function is sent to its Taylor series. -/
def taylorEquiv (hV : ∀ s, (s, (0 : Coord c)) ∈ O → s ∈ V) :
    (smoothOn O ⧸ normallyFlat hO) ≃ₐ[ℝ] MvPowerSeries (Fin c) (smoothOn V) :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_taylor hO).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (taylor_surjective hO hV))

/-- The Taylor isomorphism sends the class of a function to its Taylor series. -/
@[simp] theorem taylorEquiv_mk (hV : ∀ s, (s, (0 : Coord c)) ∈ O → s ∈ V) (f : smoothOn O) :
    taylorEquiv hO hV (Ideal.Quotient.mk _ f) = taylor hO f := rfl

/-- The tube `V × W` over `V`, where `W` is an open subset of the normal space. -/
def productTube (V : Opens E) (W : Opens (Coord c)) : Opens (E × Coord c) :=
  ⟨(V : Set E) ×ˢ (W : Set (Coord c)), V.isOpen.prod W.isOpen⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `W` contains the origin, then `V × W` contains the points `(s, 0)` with `s ∈ V`. -/
theorem zero_mem_productTube (V : Opens E) {W : Opens (Coord c)} (hW : 0 ∈ W) :
    ∀ s ∈ V, (s, (0 : Coord c)) ∈ productTube V W := fun _ hs ↦ ⟨hs, hW⟩

/-- The Taylor isomorphism for a tube `V × W`, where `W` is an open neighborhood of the origin in
the normal space, for example a ball around the origin. -/
def taylorEquivTube (V : Opens E) {W : Opens (Coord c)} (hW : 0 ∈ W) :
    (smoothOn (productTube V W) ⧸ normallyFlat (zero_mem_productTube V hW)) ≃ₐ[ℝ]
      MvPowerSeries (Fin c) (smoothOn V) :=
  taylorEquiv (zero_mem_productTube V hW) fun _ h ↦ h.1

/-- The Taylor isomorphism for a tube sends the class of a function to its Taylor series. -/
@[simp] theorem taylorEquivTube_mk (V : Opens E) {W : Opens (Coord c)} (hW : 0 ∈ W)
    (f : smoothOn (productTube V W)) :
    taylorEquivTube V hW (Ideal.Quotient.mk _ f) = taylor (zero_mem_productTube V hW) f := rfl

/-! ### Vectors in free modules with weights -/

/-- Let the `i`-th basis vector of a free module have the weight `w i`, so that `y ^ k` times this
vector has the total weight `|k| + w i`. A vector of formal power series is given by its
coefficients, sorted by the total weight. For every weight `D` there are finitely many of them. -/
def seriesSlotEquiv (S : Type) {R : Type} [CommRing S] [CommRing R] [Algebra S R] (w : Fin n → ℤ) :
    (Fin n → MvPowerSeries (Fin c) R) ≃ₗ[S] ∀ D : ℤ, Slot c w D → R where
  toFun v D := seriesSlot w D v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u i := fun k ↦ u (k.degree + w i) ⟨(i, k), by simp⟩
  left_inv _ := rfl
  right_inv u := by
    funext D ⟨⟨i, k⟩, h⟩
    obtain rfl : D = k.degree + w i := by
      simp only at h
      omega
    rfl

/-- **The Taylor isomorphism for free modules with weights.** Let `O` contain the points `(s, 0)`
with `s ∈ V` and no other points of the zero section, and let the `i`-th basis vector have the
weight `w i`. The vectors of smooth functions on `O` modulo normally flat functions are isomorphic
to the product over all weights `D` of the spaces of vectors of polynomials that have the total
weight `D`. Such a vector is given by its coefficients, which are smooth functions on `V`. -/
def taylorSlotsEquiv (hV : ∀ s, (s, (0 : Coord c)) ∈ O → s ∈ V) (w : Fin n → ℤ) :
    (Fin n → smoothOn O ⧸ normallyFlat hO) ≃ₗ[ℝ] ∀ D : ℤ, Slot c w D → smoothOn V :=
  (LinearEquiv.piCongrRight fun _ ↦ (taylorEquiv hO hV).toLinearEquiv).trans (seriesSlotEquiv ℝ w)

/-- The Taylor isomorphism for vectors is given by the Taylor coefficients of the components. -/
@[simp] theorem taylorSlotsEquiv_mk (hV : ∀ s, (s, (0 : Coord c)) ∈ O → s ∈ V) (w : Fin n → ℤ)
    (f : Fin n → smoothOn O) (D : ℤ) (x : Slot c w D) :
    taylorSlotsEquiv hO hV w (fun i ↦ Ideal.Quotient.mk _ (f i)) D x =
      MvPowerSeries.coeff x.1.2 (taylor hO (f x.1.1)) := rfl

/-- The normal Taylor map is compatible with matrices of polynomials. -/
theorem taylor_mulVec (hV : ∀ x ∈ O, x.1 ∈ V) (A : Matrix (Fin m) (Fin n) (Poly V c))
    (f : Fin n → smoothOn O) :
    (fun i ↦ taylor hO ((A.map (toSmooth hV) *ᵥ f) i)) =
      completion A *ᵥ fun j ↦ taylor hO (f j) := by
  have entries : (A.map (toSmooth hV)).map (taylor hO) = completion A :=
    Matrix.ext fun i j ↦ taylor_toSmooth hO hV (A i j)
  rw [← entries]
  exact funext fun i ↦ RingHom.map_mulVec
    (taylor hO : smoothOn O →+* MvPowerSeries (Fin c) (smoothOn V)) _ f i

/-- Let the matrices `B` and `A` be exact over the formal power series in the normal variables with
coefficients in the smooth functions on `V`. Then they are exact over the smooth functions on `O`
modulo the normally flat ones: the image under `A` of a vector `z` is normally flat if and only if
`z` is, up to a normally flat vector, the image under `B` of a vector of smooth functions. -/
theorem mulVec_mem_normallyFlat_iff (hV : ∀ x ∈ O, x.1 ∈ V) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)}
    (ex : Function.Exact (completion B).mulVec (completion A).mulVec) (z : Fin n → smoothOn O) :
    (∀ i, (A.map (toSmooth hV) *ᵥ z) i ∈ normallyFlat hO) ↔
      ∃ w : Fin l → smoothOn O, ∀ j, z j - (B.map (toSmooth hV) *ᵥ w) j ∈ normallyFlat hO := by
  have left : (∀ i, (A.map (toSmooth hV) *ᵥ z) i ∈ normallyFlat hO) ↔
      completion A *ᵥ (fun j ↦ taylor hO (z j)) = 0 := by
    simp only [← taylor_mulVec hO hV, funext_iff, ← taylor_eq_zero_iff hO, Pi.zero_apply]
  have right (w : Fin l → smoothOn O) :
      (∀ j, z j - (B.map (toSmooth hV) *ᵥ w) j ∈ normallyFlat hO) ↔
        completion B *ᵥ (fun j ↦ taylor hO (w j)) = fun j ↦ taylor hO (z j) := by
    rw [← taylor_mulVec hO hV, eq_comm, funext_iff]
    exact forall_congr' fun j ↦ by rw [← taylor_eq_zero_iff hO, map_sub, sub_eq_zero]
  rw [left, ex]
  simp only [right]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨_, hw⟩⟩
  choose w hw using fun j ↦ taylor_surjective hO (fun s hs ↦ hV _ hs) (t j)
  exact ⟨w, (congrArg _ (funext hw)).trans ht⟩

end Borel

/-! ### Complexes that are exact as complexes of sheaves -/

section Sheaf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}

/-- Two matrices of smooth functions on `V` define maps between free sheaves of modules over the
smooth functions on `V`. The condition says that the sequence of these sheaves is exact: the
composite is zero, and if a section `z` over an open set `V' ⊆ V` is annihilated by `A`, then every
point of `V'` has a neighborhood `U ⊆ V'` on which `z` is the image under `B` of a section. -/
def SheafExact {ι κ μ : Type} [Fintype κ] [Fintype μ] (A : Matrix ι κ (smoothOn V))
    (B : Matrix κ μ (smoothOn V)) : Prop :=
  A * B = 0 ∧ ∀ (V' : Opens E) (le : V' ≤ V) (z : κ → smoothOn V'),
    A.map (restrict le) *ᵥ z = 0 → ∀ s ∈ V', ∃ (U : Opens E) (le' : U ≤ V') (w : μ → smoothOn U),
      s ∈ U ∧ B.map (restrict (le'.trans le)) *ᵥ w = fun k ↦ restrict le' (z k)

variable [FiniteDimensional ℝ E]

/-- If a sequence of free sheaves of modules over the smooth functions on `V` is exact, then the
sequence of the sections over every open subset of `V` is exact. -/
theorem SheafExact.exact {ι κ μ : Type} [Fintype κ] [Fintype μ] {A : Matrix ι κ (smoothOn V)}
    {B : Matrix κ μ (smoothOn V)} (h : SheafExact A B) {V' : Opens E} (le : V' ≤ V) :
    Function.Exact (B.map (restrict le)).mulVec (A.map (restrict le)).mulVec := by
  intro z
  constructor
  · intro hz
    -- a partition of unity glues the local solutions
    refine mem_range_of_local (A := B.map (restrict le)) (u := z) fun s ↦ ?_
    obtain ⟨U, le', w, hs, hw⟩ := h.2 V' le z hz s s.2
    refine ⟨fun x k ↦ extend (w k).1 x,
      SmoothNear.pi_iff.mpr fun k ↦ smoothNear_extend (w k) ⟨s, hs⟩, ?_⟩
    filter_upwards [(U.isOpen.preimage continuous_subtypeVal).mem_nhds hs] with x hx k
    refine Eq.trans ?_ (congrArg (evalAt (⟨x, hx⟩ : U)) (congrFun hw k))
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (map_sum (evalAt (⟨x, hx⟩ : U)) _ _).symm
    rw [extend_of_mem _ hx]
    rfl
  · rintro ⟨w, rfl⟩
    have zero : A.map (restrict le) * B.map (restrict le) = 0 := by
      rw [← Matrix.map_mul, h.1, Matrix.map_zero _ (map_zero _)]
    rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]

/-- Let the action of two consecutive homogeneous matrices on the vectors of every total weight `D`
be exact as a sequence of sheaves of modules over the smooth functions on `V`. Then the matrices are
exact over the formal power series with coefficients in the smooth functions on `V`. -/
theorem exact_completion_of_sheafExact {c l m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {w₂ : Fin l → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} {B : Matrix (Fin n) (Fin l) (Poly V c)}
    (hA : Homogeneous w₀ w₁ A) (hB : Homogeneous w₁ w₂ B)
    (h : ∀ D, SheafExact (slotMatrix w₀ w₁ A D) (slotMatrix w₁ w₂ B D)) :
    Function.Exact (completion B).mulVec (completion A).mulVec :=
  (exact_completion_iff hA hB).mpr <|
    (exact_iff_slotMatrix hA hB).mpr fun D ↦ (h D).exact le_rfl

/-- **Exactness at a graded direct summand.** Let `e` be a homogeneous matrix of degree zero that
acts on the free module with the weights `w₁`. If `e` is idempotent, then the vectors `z` with
`e z = z` form a graded direct summand of this module. In every total weight `D` let the sequence of
`B` and `A` be exact at this summand as a sequence of sheaves of modules over the smooth functions
on `V`: the matrix with the rows of `A` and of `e - 1` annihilates the image of `B`, and every
section that it annihilates is locally in the image of `B`. Then a vector `z` of formal power series
with coefficients in the smooth functions on `V` is in the image of `B` if and only if `A z = 0` and
`e z = z`.

For `e = 1` this is `exact_completion_of_sheafExact`. For complexes see
`GradedComplex.exact_completion_of_summands`. -/
theorem mem_range_completion_iff_of_sheafExact {c l m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {w₂ : Fin l → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} {B : Matrix (Fin n) (Fin l) (Poly V c)}
    {e : Matrix (Fin n) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A) (hB : Homogeneous w₁ w₂ B)
    (he : Homogeneous w₁ w₁ e) (h : ∀ D, SheafExact
      (Matrix.fromRows (slotMatrix w₀ w₁ A D) (slotMatrix w₁ w₁ e D - 1)) (slotMatrix w₁ w₂ B D))
    {z : Fin n → MvPowerSeries (Fin c) (smoothOn V)} :
    (∃ t, completion B *ᵥ t = z) ↔ completion A *ᵥ z = 0 ∧ completion e *ᵥ z = z := by
  -- both conditions can be tested in every weight
  have slots (D : ℤ) : (∃ t, slotMatrix w₁ w₂ B D *ᵥ t = seriesSlot w₁ D z) ↔
      seriesSlot w₀ D (completion A *ᵥ z) = 0 ∧
        seriesSlot w₁ D (completion e *ᵥ z) = seriesSlot w₁ D z := by
    refine ((h D).exact le_rfl (seriesSlot w₁ D z)).symm.trans ?_
    change Matrix.fromRows (slotMatrix w₀ w₁ A D) (slotMatrix w₁ w₁ e D - 1) *ᵥ _ = 0 ↔ _
    rw [Matrix.fromRows_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← seriesSlot_mulVec hA,
      ← seriesSlot_mulVec he, ← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero]
  constructor
  · rintro ⟨t, ht⟩
    have both (D : ℤ) := (slots D).mp ⟨seriesSlot w₂ D t, by rw [← seriesSlot_mulVec hB, ht]⟩
    exact ⟨seriesSlot_ext w₀ fun D ↦ (both D).1, seriesSlot_ext w₁ fun D ↦ (both D).2⟩
  · rintro ⟨hz, hz'⟩
    choose t ht using fun D ↦ (slots D).mpr ⟨congrArg _ hz, congrArg _ hz'⟩
    refine ⟨(seriesSlotEquiv ℝ w₂).symm t, seriesSlot_ext w₁ fun D ↦ ?_⟩
    rw [seriesSlot_mulVec hB, ← ht D]
    exact congrArg _ (congrFun ((seriesSlotEquiv ℝ w₂).apply_symm_apply t) D)

namespace GradedComplex

variable {c : ℕ}

/-- Every homogeneous component of the complex is exact at all terms after `F₀` as a complex of
sheaves of modules over the smooth functions on `V`. -/
def SheafExact (K : GradedComplex V c) : Prop :=
  ∀ (i : ℕ) (D : ℤ), Resolution.SheafExact
    (slotMatrix (K.weight i) (K.weight (i + 1)) (K.d i) D)
    (slotMatrix (K.weight (i + 1)) (K.weight (i + 2)) (K.d (i + 1)) D)

/-- For a graded complex over `V` the following are equivalent:

1. every homogeneous component is exact at all terms after `F₀` as a complex of sheaves;
2. the products of consecutive matrices vanish, and at all terms after `F₀` a cycle of polynomials
   over an open set `V' ⊆ V` has near every point of `V'` a primitive;
3. the complex is exact at all terms after `F₀` over the polynomials on every open subset of `V`. -/
theorem sheafExact_tfae (K : GradedComplex V c) : List.TFAE [
    K.SheafExact,
    ∀ i, K.d i * K.d (i + 1) = 0 ∧ ∀ (V' : Opens E) (le : V' ≤ V)
      (z : Fin (K.rank (i + 1)) → Poly V' c), (K.d i).map (Resolution.shrink le) *ᵥ z = 0 →
        ∀ s ∈ V', ∃ (U : Opens E) (le' : U ≤ V') (w : Fin (K.rank (i + 2)) → Poly U c), s ∈ U ∧
          (K.d (i + 1)).map (Resolution.shrink (le'.trans le)) *ᵥ w =
            fun j ↦ Resolution.shrink le' (z j),
    K.PolynomialExact] := by
  have degree {V' : Opens E} (le : V' ≤ V) (i : ℕ) :
      Homogeneous (K.weight i) (K.weight (i + 1)) ((K.d i).map (Resolution.shrink le)) :=
    (K.homogeneous i).map _
  have slots {V' : Opens E} (le : V' ≤ V) (i : ℕ) (D : ℤ) :
      slotMatrix (K.weight i) (K.weight (i + 1)) ((K.d i).map (Resolution.shrink le)) D =
        (slotMatrix (K.weight i) (K.weight (i + 1)) (K.d i) D).map (restrict le) :=
    slotMatrix_map _ (K.d i) D
  have refl {V' : Opens E} (P : Poly V' c) : Resolution.shrink (le_refl V') P = P :=
    fibre_ext fun s ↦ fibre_shrink le_rfl s P
  tfae_have 1 → 3 := by
    intro h V' le i
    refine (exact_iff_slotMatrix (degree le i) (degree le (i + 1))).mpr fun D ↦ ?_
    rw [slots, slots]
    exact (h i D).exact le
  tfae_have 3 → 2 := by
    intro h i
    refine ⟨mul_eq_zero_of_exact_mulVec ?_, fun V' le z hz s hs ↦ ?_⟩
    · have same (j : ℕ) : (K.d j).map (Resolution.shrink (le_refl V)) = K.d j :=
        Matrix.ext fun a b ↦ refl (K.d j a b)
      simpa only [same] using h V le_rfl i
    · obtain ⟨w, hw⟩ := (h V' le i z).mp hz
      exact ⟨V', le_rfl, w, hs, hw.trans (funext fun j ↦ (refl (z j)).symm)⟩
  tfae_have 2 → 1 := by
    intro h i D
    refine ⟨?_, fun V' le z hz s hs ↦ ?_⟩
    · rw [← slotMatrix_mul (K.homogeneous i) (K.homogeneous (i + 1)), (h i).1]
      ext x y
      simp [slotMatrix]
    -- a cycle of weight `D` has the component of weight `D` of any primitive as a primitive
    · obtain ⟨U, le', w, mem, hw⟩ := (h i).2 V' le (assemble (K.weight (i + 1)) D z) (by
        rw [mulVec_assemble (degree le i), slots, hz]
        funext b
        simp [assemble]) s hs
      refine ⟨U, le', extract (K.weight (i + 2)) D w, mem, ?_⟩
      rw [← slots, ← extract_mulVec (degree (le'.trans le) (i + 1)), hw]
      refine (extract_map _ _ D _).trans ?_
      rw [extract_assemble]
      rfl
  tfae_finish

/-- Exactness as a complex of sheaves is exactness over the polynomials on every open subset. -/
theorem sheafExact_iff_polynomialExact {K : GradedComplex V c} :
    K.SheafExact ↔ K.PolynomialExact :=
  K.sheafExact_tfae.out 1 3

/-- **Exactness of the completed complex.** Let every homogeneous component of a graded complex be
exact at all terms after `F₀` as a complex of sheaves of modules over the smooth functions on `V`.
Then the complex is exact at these terms over the formal power series in the normal variables with
coefficients in the smooth functions on `V`, and its map at the left end is injective. -/
theorem SheafExact.exact_completion {K : GradedComplex V c} (h : K.SheafExact) :
    (∀ i, Function.Exact (completion (K.d (i + 1))).mulVec (completion (K.d i)).mulVec) ∧
      ∀ i, K.length ≤ i + 1 → Function.Injective (completion (K.d i)).mulVec := by
  have ex (i : ℕ) : Function.Exact (completion (K.d (i + 1))).mulVec (completion (K.d i)).mulVec :=
    exact_completion_of_sheafExact (K.homogeneous i) (K.homogeneous (i + 1)) (h i)
  refine ⟨ex, fun i hi u v e ↦ ?_⟩
  have : IsEmpty (Fin (K.rank (i + 1 + 1))) := by
    rw [K.rank_eq_zero (i + 1 + 1) (Nat.lt_succ_of_le hi)]
    infer_instance
  obtain ⟨t, ht⟩ := (ex i (u - v)).mp (by rw [Matrix.mulVec_sub, e, sub_self])
  rw [Subsingleton.elim t 0, Matrix.mulVec_zero] at ht
  exact sub_eq_zero.mp ht.symm

/-- Let every homogeneous component of a graded complex be exact at all terms after `F₀` as a
complex of sheaves of modules over the smooth functions on `V`, and let `O` be an open subset of the
tube over `V` that contains the points `(s, 0)` with `s ∈ V`. Then the complex is exact at these
terms over the smooth functions on `O` modulo the normally flat ones: the image of a vector `z` is
normally flat if and only if `z` is, up to a normally flat vector, the image of a vector `w` of
smooth functions. At the left end `w` has no components, so `z` itself is normally flat. -/
theorem SheafExact.mulVec_mem_normallyFlat_iff {K : GradedComplex V c} (h : K.SheafExact)
    {O : Opens (E × Coord c)} (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O) (hV : ∀ x ∈ O, x.1 ∈ V) (i : ℕ)
    (z : Fin (K.rank (i + 1)) → smoothOn O) :
    (∀ a, ((K.d i).map (toSmooth hV) *ᵥ z) a ∈ normallyFlat hO) ↔
      ∃ w : Fin (K.rank (i + 2)) → smoothOn O,
        ∀ b, z b - ((K.d (i + 1)).map (toSmooth hV) *ᵥ w) b ∈ normallyFlat hO :=
  Resolution.mulVec_mem_normallyFlat_iff hO hV (h.exact_completion.1 i) z

/-- **Exactness of the completed complex for graded direct summands.** Let `e i` be homogeneous
idempotent matrices of degree zero that act on the terms of a graded complex. The vectors `z` with
`e i z = z` form a graded direct summand `Gᵢ` of the term with the index `i`. Let the maps `d i` of
the graded complex send `Gᵢ₊₁` to `Gᵢ`, and let the composition of two of them vanish on `Gᵢ₊₂`. Let
every homogeneous component of the complex `⋯ → G₁ → G₀` be exact at the terms after `G₀` as a
complex of sheaves of modules over the smooth functions on `V`. Then this complex is exact at these
terms over the formal power series in the normal variables with coefficients in the smooth functions
on `V`.

If `V` has finitely many connected components, then every finite graded locally free module on `V`
is a graded direct summand of a graded free module of finite rank. This fact is not proved here. -/
theorem exact_completion_of_summands (K : GradedComplex V c)
    {e : ∀ i, Matrix (Fin (K.rank i)) (Fin (K.rank i)) (Poly V c)}
    (he : ∀ i, Homogeneous (K.weight i) (K.weight i) (e i)) (idem : ∀ i, e i * e i = e i)
    (maps : ∀ i, e i * (K.d i * e (i + 1)) = K.d i * e (i + 1))
    (zero : ∀ i, K.d i * (K.d (i + 1) * e (i + 2)) = 0)
    (ex : ∀ (i : ℕ) (D : ℤ) (V' : Opens E) (le : V' ≤ V)
      (z : Slot c (K.weight (i + 1)) D → smoothOn V'),
      (slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D).map (restrict le) *ᵥ z = z →
      (slotMatrix (K.weight i) (K.weight (i + 1)) (K.d i) D).map (restrict le) *ᵥ z = 0 →
        ∀ s ∈ V', ∃ (U : Opens E) (le' : U ≤ V') (w : Slot c (K.weight (i + 2)) D → smoothOn U),
          s ∈ U ∧ (slotMatrix (K.weight (i + 2)) (K.weight (i + 2)) (e (i + 2)) D).map
            (restrict (le'.trans le)) *ᵥ w = w ∧
          (slotMatrix (K.weight (i + 1)) (K.weight (i + 2)) (K.d (i + 1)) D).map
            (restrict (le'.trans le)) *ᵥ w = fun k ↦ restrict le' (z k))
    (i : ℕ) (z : Fin (K.rank (i + 1)) → MvPowerSeries (Fin c) (smoothOn V))
    (hz : completion (e (i + 1)) *ᵥ z = z) :
    completion (K.d i) *ᵥ z = 0 ↔
      ∃ t, completion (e (i + 2)) *ᵥ t = t ∧ completion (K.d (i + 1)) *ᵥ t = z := by
  have mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) (Poly V c))
      (B : Matrix (Fin m) (Fin n) (Poly V c)) :
      completion (A * B) = completion A * completion B :=
    Matrix.map_mul (f := coeToMvPowerSeries.ringHom (σ := Fin c) (R := smoothOn V))
  have hom := (K.homogeneous (i + 1)).mul (he (i + 2))
  -- a section of the free module that is annihilated by `K.d i` and by `e - 1` lies in the summand
  have sheaf (D : ℤ) : Resolution.SheafExact
      (Matrix.fromRows (slotMatrix (K.weight i) (K.weight (i + 1)) (K.d i) D)
        (slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D - 1))
      (slotMatrix (K.weight (i + 1)) (K.weight (i + 2)) (K.d (i + 1) * e (i + 2)) D) := by
    refine ⟨?_, fun V' le z hz s hs ↦ ?_⟩
    · rw [Matrix.fromRows_mul, ← slotMatrix_mul (K.homogeneous i) hom, zero, Matrix.sub_mul,
        ← slotMatrix_mul (he (i + 1)) hom, maps, Matrix.one_mul, sub_self]
      ext (x | x) y : 2
      · simp [slotMatrix]
      · rfl
    · have cycle : (slotMatrix (K.weight i) (K.weight (i + 1)) (K.d i) D).map
          (restrict le) *ᵥ z = 0 := funext fun x ↦ congrFun hz (.inl x)
      have fixed : (slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D).map
          (restrict le) *ᵥ z = z := by
        have one : ((slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D - 1).map
            (restrict le)) = (slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D).map
              (restrict le) - 1 := by
          ext x y : 2
          simp [Matrix.one_apply, apply_ite (restrict le)]
        have diff : ((slotMatrix (K.weight (i + 1)) (K.weight (i + 1)) (e (i + 1)) D - 1).map
            (restrict le)) *ᵥ z = 0 := funext fun x ↦ congrFun hz (.inr x)
        rwa [one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at diff
      obtain ⟨U, le', w, mem, ew, dw⟩ := ex i D V' le z fixed cycle s hs
      refine ⟨U, le', w, mem, ?_⟩
      rw [slotMatrix_mul (K.homogeneous (i + 1)) (he (i + 2)), Matrix.map_mul,
        ← Matrix.mulVec_mulVec, ew, dw]
  have iff := mem_range_completion_iff_of_sheafExact (K.homogeneous i) hom (he (i + 1)) sheaf
    (z := z)
  rw [mul] at iff
  refine ⟨fun h ↦ ?_, fun ⟨t, et, dt⟩ ↦ (iff.mp ⟨t, by rw [← Matrix.mulVec_mulVec, et, dt]⟩).1⟩
  obtain ⟨t, ht⟩ := iff.mpr ⟨h, hz⟩
  exact ⟨completion (e (i + 2)) *ᵥ t, by rw [Matrix.mulVec_mulVec, ← mul, idem],
    by rw [Matrix.mulVec_mulVec, ht]⟩

end GradedComplex

end Sheaf

end Resolution
