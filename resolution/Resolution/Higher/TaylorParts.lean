module

public import Resolution.Analysis.Taylor
public import Resolution.Higher.Frame
public import Resolution.Higher.Slots

/-!
# The homogeneous normal Taylor polynomials

Let `O` be an open set of the tube that contains the points `(s, 0)` with `s ∈ V`. The homogeneous
normal Taylor polynomial `τ_d f` of a smooth function `f (s, y)` on `O` consists of the terms of
degree `d` of the Taylor series of `f` in the normal variables at the points of the zero section
(`taylorComponent`). It is a polynomial in the normal variables whose coefficients are smooth
functions of the parameters. For negative `d` it is zero.

The main results are the Taylor identities of Section 8 of the paper:

* `τ_d (f g) = ∑ τ_a f · τ_b g`, where the sum is over `a + b = d` (`taylorComponent_mul`);
* `τ_d (∂_{y_j} f) = ∂_{y_j} (τ_{d + 1} f)` (`taylorComponent_directional_normal`);
* `τ_d (∂_{s_α} f) = ∂_{s_α} (τ_d f)` (`taylorComponent_directional_parameter`).

The last two say together that the constant frame of the tube has the weights `0` for the
parameters and `-1` for the normal variables (`taylorComponent_smoothFrame`). They follow from the
corresponding statements on the normal Taylor map (`taylor_directional_normal` and
`coeff_taylor_directional_parameter`). On the functions that are defined by polynomials, `τ_d` is
the projection to the homogeneous component of degree `d` (`taylorComponent_toSmooth`).
-/

@[expose] public section

noncomputable section

open DirectSum Filter MvPolynomial TopologicalSpace Topology
open scoped ContDiff
open Submersion (Smooth)
open Submersion.Formal (D horizontal jet joint)

namespace Resolution

/-! ### The homogeneous components of power series -/

section Series

variable {S : Type} [CommRing S] {c : ℕ}

/-- The component of degree `d` of a formal power series, as a polynomial. It is zero if `d` is
negative. -/
def seriesPart (d : ℤ) : MvPowerSeries (Fin c) S →ₗ[S] MvPolynomial (Fin c) S :=
  HolFol.degCut (polyPiece S S c) (· = d) ∘ₗ MvPowerSeries.truncTotal (d.toNat + 1)

theorem coeff_seriesPart (d : ℤ) (T : MvPowerSeries (Fin c) S) (l : Fin c →₀ ℕ) :
    (seriesPart d T).coeff l =
      if (l.degree : ℤ) = d then MvPowerSeries.coeff l T else 0 := by
  rw [seriesPart, LinearMap.comp_apply, HolFol.degCut_eq, coeff_decompose_polyPiece]
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  exact MvPowerSeries.coeff_truncTotal T (by omega)

theorem seriesPart_mem {k : Type} [CommRing k] [Algebra k S] (d : ℤ)
    (T : MvPowerSeries (Fin c) S) : seriesPart d T ∈ polyPiece k S c d := fun l hl ↦ by
  by_contra h
  exact hl ((coeff_seriesPart d T l).trans (ite_eq_right h))

/-- There are no terms of negative degree. -/
theorem seriesPart_eq_zero {d : ℤ} (hd : d < 0) (T : MvPowerSeries (Fin c) S) :
    seriesPart d T = 0 :=
  MvPolynomial.ext _ _ fun l ↦ (coeff_seriesPart d T l).trans (ite_eq_right (by omega))

/-- The components of a polynomial. -/
theorem seriesPart_coe {k : Type} [CommRing k] [Algebra k S] (d : ℤ) (P : MvPolynomial (Fin c) S) :
    seriesPart d (P : MvPowerSeries (Fin c) S) = decompose (polyPiece k S c) P d :=
  MvPolynomial.ext _ _ fun l ↦ by
    rw [coeff_seriesPart, coeff_decompose_polyPiece, MvPolynomial.coeff_coe]

/-- The component of degree `d` of a product is the sum of the products of the components of the
degrees `a` and `b` with `a + b = d`. -/
theorem seriesPart_mul (d : ℤ) (T U : MvPowerSeries (Fin c) S) :
    seriesPart d (T * U) = ∑ a ∈ Finset.Icc 0 d, seriesPart a T * seriesPart (d - a) U := by
  refine MvPolynomial.ext _ _ fun l ↦ ?_
  rw [coeff_seriesPart, MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul, coeff_seriesPart]
  rw [Finset.sum_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have sum : (p.1.degree : ℤ) + p.2.degree = d := by
      rw [← h, ← Finset.mem_antidiagonal.1 hp, map_add, Nat.cast_add]
    rw [Finset.sum_eq_single_of_mem (p.1.degree : ℤ) (Finset.mem_Icc.2 (by omega))
      fun a _ ha ↦ by rw [ite_eq_right (Ne.symm ha), zero_mul], ite_eq_left rfl,
      ite_eq_left (by omega)]
  · refine (Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun a _ ↦ ?_).symm
    have sum : (p.1.degree : ℤ) + p.2.degree = l.degree := by
      rw [← Finset.mem_antidiagonal.1 hp, map_add, Nat.cast_add]
    split_ifs with h₁ h₂
    · exact absurd (by omega) h
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- The component of degree `d` of a partial derivative is the partial derivative of the component
of degree `d + 1`. -/
theorem seriesPart_pderiv (d : ℤ) (j : Fin c) (T : MvPowerSeries (Fin c) S) :
    seriesPart d (MvPowerSeries.pderiv j T) = pderiv j (seriesPart (d + 1) T) := by
  refine MvPolynomial.ext _ _ fun l ↦ ?_
  rw [coeff_seriesPart, MvPowerSeries.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_seriesPart,
    map_add, Finsupp.degree_single, ite_mul, zero_mul]
  exact ite_congr (by rw [Nat.cast_add, Nat.cast_one, add_left_inj]) (fun _ ↦ rfl) fun _ ↦ rfl

end Series

/-! ### The Taylor map and derivatives -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}
  {O : Opens (E × Coord c)}

/-- If a globally smooth function, with the normal variable written first, agrees with `f` near a
point of `O`, then its derivatives agree with those of `f` near this point. -/
private theorem taylorParts_near_directional {f : smoothOn O} {F : Smooth (Coord c × E)}
    {x₀ : E × Coord c} (hx : x₀ ∈ O) (h : ∀ᶠ x in 𝓝 x₀, F.val (x.2, x.1) = extend f.1 x)
    (w : E × Coord c) :
    ∀ᶠ x in 𝓝 x₀, (D (w.2, w.1) F).val (x.2, x.1) = extend (directional O w f).1 x := by
  filter_upwards [h.eventually_nhds, O.isOpen.mem_nhds hx] with x near mem
  rw [extend_of_mem _ mem, directional_apply w (g := extend f.1) (extend_coe f.1) ⟨x, mem⟩]
  have swap : HasFDerivAt (fun z : E × Coord c ↦ (z.2, z.1))
      ((ContinuousLinearMap.snd ℝ E (Coord c)).prod (ContinuousLinearMap.fst ℝ E (Coord c))) x :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have chain := ((Submersion.Formal.smooth F).differentiable (by simp)
    (x.2, x.1)).hasFDerivAt.comp x swap
  exact (congrArg (· w) ((EventuallyEq.fderiv_eq near).symm.trans chain.fderiv)).symm

variable [FiniteDimensional ℝ E] (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)

/-- The normal Taylor map sends the derivative with respect to a normal variable to the formal
partial derivative. -/
theorem taylor_directional_normal (j : Fin c) (f : smoothOn O) :
    taylor hO (directional O (0, Pi.single j 1) f) = MvPowerSeries.pderiv j (taylor hO f) := by
  refine MvPowerSeries.ext fun k ↦ Subtype.ext (funext fun s ↦ ?_)
  obtain ⟨F, hF⟩ := exists_smooth_swap (smoothNear_extend f ⟨_, hO s s.2⟩)
  have series := (taylorSeries_eq_joint hF).self_of_nhds
  have series' := (taylorSeries_eq_joint
    (taylorParts_near_directional (hO s s.2) hF (0, Pi.single j 1))).self_of_nhds
  have axis : ((Pi.single j 1, 0) : Coord c × E) = horizontal E j :=
    congrArg (·, (0 : E)) (Pi.basisFun_apply ℝ (Fin c) j).symm
  rw [MvPowerSeries.coeff_pderiv]
  change MvPowerSeries.coeff k (taylorSeries fun y ↦ extend _ ((s : E), y)) =
    MvPowerSeries.coeff (k + Finsupp.single j 1) (taylorSeries fun y ↦ extend f.1 ((s : E), y)) *
      (evalAt s : smoothOn V →+* ℝ) ((k j : smoothOn V) + 1)
  rw [series, series', axis, RingHom.map_add, map_natCast, map_one, ← MvPowerSeries.coeff_pderiv]
  exact congrArg (MvPowerSeries.coeff k) (Submersion.Formal.expand_D _ _ j F).symm

/-- The normal Taylor map sends the derivative in the direction of a parameter to the derivative of
the coefficients. -/
theorem coeff_taylor_directional_parameter (v : E) (f : smoothOn O) (k : Fin c →₀ ℕ) :
    MvPowerSeries.coeff k (taylor hO (directional O (v, 0) f)) =
      directional V v (MvPowerSeries.coeff k (taylor hO f)) := by
  refine Subtype.ext (funext fun s ↦ ?_)
  obtain ⟨F, hF⟩ := exists_smooth_swap (smoothNear_extend f ⟨_, hO s s.2⟩)
  have series' := (taylorSeries_eq_joint
    (taylorParts_near_directional (hO s s.2) hF (v, 0))).self_of_nhds
  let G := jet (Submersion.Formal.word (horizontal E) k) F
  have near : extend (MvPowerSeries.coeff k (taylor hO f)).1 =ᶠ[𝓝 (s : E)]
      fun t ↦ G.val (0, t) / Submersion.Formal.factorial k := by
    filter_upwards [taylorSeries_eq_joint hF, V.isOpen.mem_nhds s.2] with t ht mem
    exact (extend_of_mem _ mem).trans (congrArg (MvPowerSeries.coeff k) ht)
  have chain := (((Submersion.Formal.smooth G).differentiable (by simp)
    (0, (s : E))).hasFDerivAt.comp (s : E) (hasFDerivAt_prodMk_right (0 : Coord c) (s : E)))
  rw [directional_apply v (extend_coe (MvPowerSeries.coeff k (taylor hO f)).1) s, near.fderiv_eq]
  refine (congrArg (MvPowerSeries.coeff k) series').trans (Eq.trans ?_
    (congrArg (· v) (chain.mul_const (Submersion.Formal.factorial k)⁻¹).fderiv).symm)
  rw [Submersion.Formal.joint_coeff, Submersion.Formal.jet_D, div_eq_mul_inv, mul_comm]
  rfl

/-! ### The homogeneous Taylor polynomials -/

/-- **The homogeneous normal Taylor polynomials.** For a smooth function `f (s, y)` on `O` this is
the sum `τ_d f` of the terms of degree `d` of the Taylor series of `f` in the normal variables at
the points of the zero section. It is a homogeneous polynomial of degree `d` in the normal variables
whose coefficients are smooth functions of the parameters, and it is zero if `d` is negative. -/
def taylorComponent (d : ℤ) : smoothOn O →ₗ[ℝ] Poly V c :=
  (seriesPart d).restrictScalars ℝ ∘ₗ (taylor hO).toLinearMap

theorem taylorComponent_apply (d : ℤ) (f : smoothOn O) :
    taylorComponent hO d f = seriesPart d (taylor hO f) := rfl

theorem coeff_taylorComponent (d : ℤ) (f : smoothOn O) (l : Fin c →₀ ℕ) :
    (taylorComponent hO d f).coeff l =
      if (l.degree : ℤ) = d then MvPowerSeries.coeff l (taylor hO f) else 0 :=
  coeff_seriesPart d _ l

theorem taylorComponent_mem (d : ℤ) (f : smoothOn O) :
    taylorComponent hO d f ∈ polyPiece ℝ (smoothOn V) c d := seriesPart_mem d _

theorem taylorComponent_eq_zero {d : ℤ} (hd : d < 0) (f : smoothOn O) :
    taylorComponent hO d f = 0 :=
  seriesPart_eq_zero hd _

/-- The homogeneous Taylor polynomials of the function defined by a polynomial are the homogeneous
components of this polynomial. -/
theorem taylorComponent_toSmooth (hV : ∀ x ∈ O, x.1 ∈ V) (d : ℤ) (P : Poly V c) :
    taylorComponent hO d (toSmooth hV P) = decompose (polyPiece ℝ (smoothOn V) c) P d := by
  rw [taylorComponent_apply, taylor_toSmooth, seriesPart_coe (k := ℝ)]

/-- The Taylor polynomials of a product, the first of the Taylor identities of Section 8 of the
paper: `τ_d (f g) = ∑ τ_a f · τ_b g`, where the sum is over the degrees `a` and `b` with
`a + b = d`. -/
theorem taylorComponent_mul (d : ℤ) (f g : smoothOn O) :
    taylorComponent hO d (f * g) =
      ∑ a ∈ Finset.Icc 0 d, taylorComponent hO a f * taylorComponent hO (d - a) g := by
  rw [taylorComponent_apply, map_mul, seriesPart_mul]
  rfl

/-- The Taylor polynomials of the derivative with respect to a normal variable, the second of the
Taylor identities of Section 8 of the paper: `τ_d (∂_{y_j} f) = ∂_{y_j} (τ_{d + 1} f)`. -/
theorem taylorComponent_directional_normal (d : ℤ) (j : Fin c) (f : smoothOn O) :
    taylorComponent hO d (directional O (0, Pi.single j 1) f) =
      pderiv j (taylorComponent hO (d + 1) f) := by
  rw [taylorComponent_apply, taylor_directional_normal, seriesPart_pderiv]
  rfl

/-- The Taylor polynomials of the derivative in the direction of a parameter, the third of the
Taylor identities of Section 8 of the paper: `τ_d (∂_{s_α} f) = ∂_{s_α} (τ_d f)`. Here the
derivative acts on the coefficients of the polynomial. -/
theorem taylorComponent_directional_parameter (d : ℤ) (v : E) (f : smoothOn O) :
    taylorComponent hO d (directional O (v, 0) f) =
      coefficientwise (directional V v) (taylorComponent hO d f) := by
  refine MvPolynomial.ext _ _ fun l ↦ ?_
  rw [coeff_coefficientwise, coeff_taylorComponent, coeff_taylorComponent,
    coeff_taylor_directional_parameter, apply_ite (directional V v), map_zero]

/-- The Taylor polynomials of the derivatives along the constant frame of the tube. The fields of
the frame have the weight `0` for the parameters and `-1` for the normal variables. -/
theorem taylorComponent_smoothFrame (β : Module.Basis (Fin e) ℝ E) (d : ℤ) (a : Fin (e + c))
    (f : smoothOn O) :
    taylorComponent hO d (smoothFrame β O a f) =
      polyFrame V c β a (taylorComponent hO (d - frameWeight e c a) f) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · rw [smoothFrame, frame, polyFrame, frameWeight, Fin.append_left, Fin.append_left,
      Fin.append_left, sub_zero]
    exact taylorComponent_directional_parameter hO d (β i) f
  · rw [smoothFrame, frame, polyFrame, frameWeight, Fin.append_right, Fin.append_right,
      Fin.append_right, sub_neg_eq_add]
    exact taylorComponent_directional_normal hO d j f

end Smooth

end Resolution
