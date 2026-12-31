module

public import Resolution.Analysis.Dilation
public import Resolution.Perfection.Basic
public import Resolution.Perfection.Cycles
public import Resolution.Perfection.Representatives
public import Resolution.Perfection.Tor

/-!
# Perfection and exactness of the polynomial resolution

Let a complex of graded free modules over the polynomials with smooth coefficients be exact. Near a
point of the zero section the smooth image of its first matrix is locally perfect if and only if the
complex is exact over the smooth germs, with unchanged matrices (Theorem 5.3 of the paper). Then the
smooth germs are Tor-independent of the polynomial image.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### Local perfection and exactness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c : ℕ}

/-- A complex that is exact over the polynomials on every open subset of `V` is exact over the
polynomials on `V`. -/
private theorem exact_of_polynomialExact {K : GradedComplex V c} (ex : K.PolynomialExact) (i : ℕ) :
    Function.Exact (K.d (i + 1)).mulVec (K.d i).mulVec := by
  have refl {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Poly V c)) :
      A.map (Resolution.shrink (le_refl V)) = A :=
    Matrix.ext fun i j ↦ fibre_ext fun s ↦ fibre_shrink le_rfl s (A i j)
  simpa only [refl] using ex V le_rfl i

/-- **One step of the induction.** If the relations between the columns of a differential have a
finite free resolution near `(s₀, 0)`, then those of the next differential have one as well, and the
complex is exact between the two at all points near `(s₀, 0)`. -/
private theorem resolvable_succ [FiniteDimensional ℝ E] {K : GradedComplex V c}
    (ex : K.PolynomialExact) (s₀ : V) {i : ℕ}
    (h : ∃ k, Resolvable k (valueMatrix (K.d i)) ((s₀ : E), (0 : Coord c))) :
    (∃ k, Resolvable k (valueMatrix (K.d (i + 1))) ((s₀ : E), (0 : Coord c))) ∧
      ∀ᶠ q in 𝓝 ((s₀ : E), (0 : Coord c)),
        ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) q := by
  obtain ⟨k, res⟩ := h
  obtain ⟨n, _, N, rel, res'⟩ := res.succ
  have fg : (LinearMap.ker ((K.d i).map (toGerm s₀ 0)).mulVecLin).FG :=
    fg_ker_of_relations rel (smoothMatrix_valueMatrix (K.d i) s₀ 0)
  have exact := (exact_toGerm_iff.mp (exact_toGerm_zero_of_fg (K.homogeneous i)
    (K.homogeneous (i + 1)) (exact_of_polynomialExact ex i) s₀ fg)).2
  obtain ⟨B', sB', eqB'⟩ : ∃ B' : E × Coord c → Matrix (Fin (K.rank (i + 1 + 1))) n ℝ,
      SmoothMatrix B' ((s₀ : E), 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix (K.d (i + 1)) x * B' x = N x := by
    refine exists_smooth_factor fun j ↦ exact (fun x ↦ (N x).col j)
      (SmoothNear.pi_iff.mpr fun a ↦ rel.smooth a j) ?_
    filter_upwards [rel.mul_eq_zero] with x hx
    exact funext fun a ↦ congrFun (congrFun hx a) j
  obtain ⟨A', sA', eqA'⟩ : ∃ A' : E × Coord c → Matrix n (Fin (K.rank (i + 1 + 1))) ℝ,
      SmoothMatrix A' ((s₀ : E), 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), N x * A' x = valueMatrix (K.d (i + 1)) x := by
    refine exists_smooth_factor fun j ↦ rel.exists_eq.self_of_nhds
      (fun x ↦ (valueMatrix (K.d (i + 1)) x).col j)
      (SmoothNear.pi_iff.mpr fun a ↦ smoothMatrix_valueMatrix (K.d (i + 1)) s₀ 0 a j) ?_
    filter_upwards [(isOpen_tube V c).mem_nhds s₀.2] with x hx
    have zero := valueMatrix_mul_eq_zero
      (mul_eq_zero_of_exact_mulVec (exact_of_polynomialExact ex i)) hx
    exact funext fun a ↦ congrFun (congrFun zero a) j
  refine ⟨⟨_, res'.of_mul_eq sA' sB' eqA' eqB'⟩, ?_⟩
  filter_upwards [rel.exists_eq, eqB'.eventually_nhds, sB'.eventually] with
    q hq eq sq z hz cycle
  obtain ⟨w, sw, hw⟩ := hq z hz cycle
  refine ⟨fun x ↦ B' x *ᵥ w x, sq.mulVec sw, ?_⟩
  filter_upwards [hw, eq] with x hx ex
  rw [Matrix.mulVec_mulVec, ex, hx]

/-- Local perfection at a point of the zero section gives exactness over the smooth germs on a
product neighborhood of this point. -/
private theorem exists_smoothExact_of_locallyPerfect [FiniteDimensional ℝ E] {K : GradedComplex V c}
    (ex : K.PolynomialExact) {s₀ : V} (h : LocallyPerfect (K.d 0) s₀ 0) :
    ∃ (V' : Opens E) (ε : ℝ), (s₀ : E) ∈ V' ∧ 0 < ε ∧
      ∀ (s : V) (y : Coord c), (s : E) ∈ V' → ‖y‖ < ε → K.SmoothExact s y := by
  have res (i : ℕ) : ∃ k, Resolvable k (valueMatrix (K.d i)) ((s₀ : E), (0 : Coord c)) := by
    induction i with
    | zero => exact h.exists_resolvable
    | succ i ih => exact (resolvable_succ ex s₀ ih).1
  have all : ∀ᶠ q in 𝓝 ((s₀ : E), (0 : Coord c)), ∀ i ∈ Finset.range K.length,
      ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) q :=
    (Finset.eventually_all _).mpr fun i _ ↦ (resolvable_succ ex s₀ (res i)).2
  obtain ⟨S, hS, T, hT, sub⟩ := mem_nhds_prod_iff.mp all
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨⟨interior S, isOpen_interior⟩, ε, mem_interior_iff_mem_nhds.mpr hS, pos,
    fun s y hs hy i ↦ ?_⟩
  by_cases hi : i < K.length
  · refine exact_toGerm_of_exactNear
      (mul_eq_zero_of_exact_mulVec (exact_of_polynomialExact ex i)) ?_
    exact sub (Set.mk_mem_prod (interior_subset hs) (ball (mem_ball_zero_iff.mpr hy))) i
      (Finset.mem_range.mpr hi)
  · have : IsEmpty (Fin (K.rank (i + 1))) := by
      rw [K.rank_eq_zero (i + 1) (by lia)]
      infer_instance
    intro z
    rw [Subsingleton.elim z 0, Matrix.mulVec_zero]
    exact iff_of_true rfl ⟨0, Subsingleton.elim _ _⟩

/-- Exactness over the smooth germs on a product neighborhood extends to the whole tube over its
base by the dilations of the normal space. -/
private theorem smoothExact_of_forall_norm_lt {K : GradedComplex V c} (ex : K.PolynomialExact)
    {ε : ℝ} (pos : 0 < ε) {s : V} (h : ∀ y : Coord c, ‖y‖ < ε → K.SmoothExact s y) (y : Coord c) :
    K.SmoothExact s y := by
  obtain ⟨t, ht, small⟩ : ∃ t : ℝ, t ≠ 0 ∧ ‖t • y‖ < ε := by
    have pos' : 0 < ‖y‖ + 1 := by positivity
    refine ⟨ε / (‖y‖ + 1), (div_pos pos pos').ne', ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (div_pos pos pos').le, div_mul_eq_mul_div, div_lt_iff₀ pos']
    exact mul_lt_mul_of_pos_left (lt_add_one _) pos
  exact fun i ↦ exact_toGerm_of_exactNear
    (mul_eq_zero_of_exact_mulVec (exact_of_polynomialExact ex i)) <|
    ExactNear.of_smul (K.homogeneous i) (K.homogeneous (i + 1)) ht
      (exact_toGerm_iff.mp (h _ small i)).2

/-- If the complex is exact over the smooth germs at all points of a neighborhood, then its values
are a finite free resolution, so the smooth image is locally perfect. -/
private theorem locallyPerfect_of_smoothExact {K : GradedComplex V c} {s₀ : V} {y₀ : Coord c}
    {V' : Opens E} (hs : (s₀ : E) ∈ V')
    (h : ∀ (s : V) (y : Coord c), (s : E) ∈ V' → K.SmoothExact s y) :
    LocallyPerfect (K.d 0) s₀ y₀ := by
  let U : Opens (E × Coord c) := ⟨{x | x.1 ∈ V' ⊓ V}, isOpen_tube (V' ⊓ V) c⟩
  have hU : ∀ x ∈ U, x.1 ∈ V := fun x hx ↦ hx.2
  refine ⟨U, fun i ↦ K.rank (i + 1), K.length, (K.d 0).map (toSmooth hU),
    fun i ↦ (K.d (i + 1)).map (toSmooth hU), ⟨hs, s₀.2⟩,
    fun i hi ↦ K.rank_eq_zero (i + 1) (by lia), fun s y hx ↦ ⟨?_, ?_, fun i ↦ ?_⟩⟩
  · rw [map_germOn_toSmooth]
    rfl
  · rw [map_germOn_toSmooth, map_germOn_toSmooth]
    exact h s y hx.1 0
  · rw [map_germOn_toSmooth, map_germOn_toSmooth]
    exact h s y hx.1 (i + 1)

/-- **Perfection and realization** (Theorem 5.3). Let `K` be a finite graded resolution over the
polynomials with smooth coefficients, and let `s₀` be a parameter. The following are equivalent:

* the smooth image of the first matrix is locally perfect at the point `(s₀, 0)`;
* over the smooth germs `K` is exact at all points of a product neighborhood of `(s₀, 0)`;
* over the smooth germs `K` is exact at all points of the tube over a neighborhood of `s₀`. -/
theorem GradedComplex.locallyPerfect_tfae [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : K.PolynomialExact) (s₀ : V) :
    [LocallyPerfect (K.d 0) s₀ 0,
      ∃ (V' : Opens E) (ε : ℝ), (s₀ : E) ∈ V' ∧ 0 < ε ∧
        ∀ (s : V) (y : Coord c), (s : E) ∈ V' → ‖y‖ < ε → K.SmoothExact s y,
      ∃ V' : Opens E, (s₀ : E) ∈ V' ∧
        ∀ (s : V) (y : Coord c), (s : E) ∈ V' → K.SmoothExact s y].TFAE := by
  tfae_have 1 → 2 := exists_smoothExact_of_locallyPerfect ex
  tfae_have 2 → 3 := fun ⟨V', _, hs, pos, h⟩ ↦
    ⟨V', hs, fun s y hy ↦ smoothExact_of_forall_norm_lt ex pos (fun y ↦ h s y hy) y⟩
  tfae_have 3 → 1 := fun ⟨_, hs, h⟩ ↦ locallyPerfect_of_smoothExact hs h
  tfae_finish

/-- **Tor-independence.** Let `K` be a finite graded resolution over the polynomials with smooth
coefficients that is exact over the smooth germs at the point `(s, y)`. Then, over every open subset
`V'` of `V` that contains `s`, the smooth image is the base change of the polynomial image, and the
positive `Tor` groups of the smooth germs and the polynomial image vanish. -/
theorem GradedComplex.torIndependent_of_smoothExact (K : GradedComplex V c)
    (ex : K.PolynomialExact) (le : V' ≤ V) (s : V') (y : Coord c)
    (h : K.SmoothExact ⟨s, le s.2⟩ y) :
    letI := germAlgebra s y
    Function.Injective (comparison ((K.d 0).map (Resolution.shrink le)) s y) ∧
      LinearMap.range (comparison ((K.d 0).map (Resolution.shrink le)) s y) =
        imageAt ((K.d 0).map (Resolution.shrink le)) s y ∧
      ∀ i, IsZero (((Tor (ModuleCat (Poly V' c)) (i + 1)).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of _ (LinearMap.range ((K.d 0).map (Resolution.shrink le)).mulVecLin))) := by
  let := germAlgebra s y
  have exact (i : ℕ) : Function.Exact
      (((K.d (i + 1)).map (Resolution.shrink le)).map (toGerm s y)).mulVec
      (((K.d i).map (Resolution.shrink le)).map (toGerm s y)).mulVec := by
    rw [map_toGerm_shrink, map_toGerm_shrink]
    exact h i
  have zero : (K.d 0).map (Resolution.shrink le) * (K.d 1).map (Resolution.shrink le) = 0 :=
    mul_eq_zero_of_exact_mulVec (ex V' le 0)
  exact ⟨comparison_injective zero (exact 0), range_comparison _ s y,
    fun i ↦ isZero_tor_of_exact (fun i ↦ (K.d i).map (Resolution.shrink le)) (ex V' le)
      (SmoothGerm ((s : E), y)) (exact (i + 1))⟩

end Resolution
