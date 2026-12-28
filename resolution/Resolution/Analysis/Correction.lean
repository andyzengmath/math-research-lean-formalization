module

public import Resolution.Algebra.Families
public import Resolution.Analysis.Hadamard
public import Submersion.Formal.Borel

/-!
# Correcting the Taylor series along the zero section

A cycle of germs at the zero section is, up to a boundary, flat along the zero section: the Taylor
coefficients are corrected weight by weight and realized by the relative Borel lemma.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace Set
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)
open Submersion (Smooth)
open Submersion.Formal (Series base joint Regular)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-! ### Power series one weight at a time -/

/-- The coefficients of weight `D` of a vector of power series. -/
private def seriesSlot {n : ℕ} (w : Fin n → ℤ) (D : ℤ) (v : Fin n → Series c) :
    Slot c w D → ℝ :=
  fun x ↦ MvPowerSeries.coeff x.1.2 (v x.1.1)

/-- A vector of power series is determined by its coefficients in all weights. -/
private theorem ext_of_seriesSlot {n : ℕ} (w : Fin n → ℤ) {u v : Fin n → Series c}
    (h : ∀ D, seriesSlot w D u = seriesSlot w D v) : u = v := by
  funext i
  refine MvPowerSeries.ext fun k ↦ ?_
  exact congrFun (h (k.degree + w i)) ⟨(i, k), by simp⟩

/-- A homogeneous polynomial matrix acts on the coefficients of weight `D` of a vector of power
series by the same finite matrix as on polynomials. -/
private theorem seriesSlot_mulVec {A : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    (hA : Homogeneous w₀ w₁ A) (D : ℤ) (v : Fin b → Series c) :
    seriesSlot w₀ D ((A.map fun p ↦ (p : Series c)) *ᵥ v) =
      slotMatrix w₀ w₁ A D *ᵥ seriesSlot w₁ D v := by
  classical
  -- truncate at a multidegree above all monomials of weight `D` on both sides
  let top : Fin c →₀ ℕ := (∑ x : Slot c w₀ D, x.1.2) + ∑ y : Slot c w₁ D, y.1.2
  have le₀ (x : Slot c w₀ D) : x.1.2 ≤ top :=
    (Finset.single_le_sum (f := fun x : Slot c w₀ D ↦ x.1.2) (fun _ _ ↦ zero_le)
      (Finset.mem_univ x)).trans le_self_add
  have le₁ (y : Slot c w₁ D) : y.1.2 ≤ top :=
    (Finset.single_le_sum (f := fun y : Slot c w₁ D ↦ y.1.2) (fun _ _ ↦ zero_le)
      (Finset.mem_univ y)).trans le_add_self
  let v' : Fin b → MvPolynomial (Fin c) ℝ := fun i ↦ MvPowerSeries.trunc' ℝ top (v i)
  have eq (i) {k : Fin c →₀ ℕ} (h : k ≤ top) :
      (v' i).coeff k = MvPowerSeries.coeff k (v i) := by
    simp [v', MvPowerSeries.coeff_trunc', h]
  have right : seriesSlot w₁ D v = extract w₁ D v' := funext fun y ↦ (eq _ (le₁ y)).symm
  rw [right, ← extract_mulVec hA]
  funext x
  change MvPowerSeries.coeff x.1.2 (∑ i, (A x.1.1 i : Series c) * v i) =
    (∑ i, A x.1.1 i * v' i).coeff x.1.2
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPowerSeries.coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [coeff_coe, eq]
  exact (Finset.HasAntidiagonal.mem_antidiagonal.mp hp ▸ le_add_self : p.2 ≤ x.1.2).trans (le₀ x)

omit [FiniteDimensional ℝ E] in
/-- Let `N` and `M` be exact over the polynomials with smooth coefficients. Power series with smooth
coefficients that are annihilated by the fibres of `M` are images under the fibres of `N` of power
series with smooth coefficients. -/
private theorem exists_formal_solution {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : Function.Exact N.mulVec M.mulVec) {Z : Fin b → E → Series c}
    (reg : ∀ j, Regular (V : Set E) (Z j))
    (cycle : ∀ s : V, ((M.map (fibre s)).map fun p ↦ (p : Series c)) *ᵥ (fun j ↦ Z j s) = 0) :
    ∃ W : Fin e → E → Series c, (∀ j, Regular (V : Set E) (W j)) ∧
      ∀ s : V, ((N.map (fibre s)).map fun p ↦ (p : Series c)) *ᵥ (fun j ↦ W j s) =
        fun j ↦ Z j s := by
  have hMs (s : V) : Homogeneous w₀ w₁ (M.map (fibre s)) := hM.map _
  have hNs (s : V) : Homogeneous w₁ w₂ (N.map (fibre s)) := hN.map _
  -- the part of weight `D` of `Z` is a vector of polynomials with smooth coefficients, and a cycle
  let ζ (D : ℤ) (x : Slot c w₁ D) : smoothOn V :=
    ⟨fun s ↦ MvPowerSeries.coeff x.1.2 (Z x.1.1 s), _, reg x.1.1 x.1.2, fun _ ↦ rfl⟩
  have value (D : ℤ) (s : V) :
      (fun b ↦ fibre s (assemble w₁ D (ζ D) b)) = assemble w₁ D (seriesSlot w₁ D fun j ↦ Z j s) :=
    assemble_map _ w₁ D (ζ D)
  have cycles (D : ℤ) : M *ᵥ assemble w₁ D (ζ D) = 0 := by
    funext i
    refine fibre_ext fun s ↦ ?_
    refine (congrFun (fibre_mulVec s M _) i).trans ?_
    rw [value, mulVec_assemble (hMs s), ← seriesSlot_mulVec (hMs s), cycle]
    simp [assemble, seriesSlot]
  choose U hU using fun D ↦ (ex _).mp (cycles D)
  choose g hg eg using fun (j : Fin e) (k : Fin c →₀ ℕ) ↦ ((U (k.degree + w₂ j) j).coeff k).2
  let W (j : Fin e) (s : E) : Series c := fun k ↦ g j k s
  have slots (D : ℤ) (s : V) :
      seriesSlot w₂ D (fun j ↦ W j s) = extract w₂ D fun j ↦ fibre s (U D j) := by
    funext x
    obtain ⟨⟨j, k⟩, h⟩ := x
    obtain rfl : D = k.degree + w₂ j := by
      simp only at h
      omega
    exact (eg j k s).trans (coeff_fibre s _ k).symm
  refine ⟨W, hg, fun s ↦ ext_of_seriesSlot w₁ fun D ↦ ?_⟩
  rw [seriesSlot_mulVec (hNs s), slots, ← extract_mulVec (hNs s), ← fibre_mulVec, hU, value,
    extract_assemble]

/-! ### Taylor series along the zero section

The normal variable comes first in `Smooth (Coord c × E)`, and `joint c E F s` is the Taylor series
at `y = 0` of `F (y, s)`. -/

/-- The Taylor series at the origin of a function that is given by a polynomial near the origin is
this polynomial. -/
private theorem base_eq_coe {f : Smooth (Coord c)} {p : MvPolynomial (Fin c) ℝ}
    (h : ∀ᶠ y in 𝓝 (0 : Coord c), f.val y = eval y p) : base c f = (p : Series c) := by
  suffices ∃ g : Smooth (Coord c), (∀ y, g.val y = eval y p) ∧ base c g = (p : Series c) by
    obtain ⟨g, hg, e⟩ := this
    rw [← e]
    exact Submersion.Formal.base_near (h.mono fun y hy ↦ hy.trans (hg y).symm)
  clear h
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨⟨fun _ ↦ r, show ContDiff ℝ ∞ (fun _ : Coord c ↦ r) from contDiff_const⟩,
      fun y ↦ (eval_C r).symm, ?_⟩
    rw [coe_C]
    exact Submersion.Formal.expand_scalar _ _ _ _ fun _ ↦ rfl
  | add p q hp hq =>
    obtain ⟨f, hf, ef⟩ := hp
    obtain ⟨g, hg, eg⟩ := hq
    refine ⟨f + g, fun y ↦ ?_, by rw [map_add, ef, eg, coe_add]⟩
    rw [map_add, ← hf, ← hg]
    rfl
  | mul_X p i hp =>
    obtain ⟨f, hf, ef⟩ := hp
    refine ⟨f * Submersion.Formal.coordinate i, fun y ↦ ?_, by
      rw [map_mul, ef, Submersion.Formal.coordinate_taylor, coe_mul, coe_X]⟩
    rw [map_mul, ← hf, eval_X]
    rfl

/-- A function smooth near `(s₀, 0)` agrees near this point with a globally smooth function, here
written with the normal variable first. -/
private theorem exists_smooth_swap {f : E × Coord c → ℝ} {s₀ : E} (h : SmoothNear f (s₀, 0)) :
    ∃ F : Smooth (Coord c × E), ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = f x := by
  obtain ⟨g, hg, eq⟩ := h.exists_contDiff
  exact ⟨⟨fun x ↦ g (x.2, x.1), show ContDiff ℝ ∞ fun x : Coord c × E ↦ g (x.2, x.1) from
    hg.comp (contDiff_snd.prodMk contDiff_fst)⟩, eq⟩

omit [FiniteDimensional ℝ E] in
/-- The Taylor series along the zero section of the function defined by a polynomial with smooth
coefficients are the fibres of the polynomial. -/
private theorem joint_eq_fibre {F : Smooth (Coord c × E)} {P : Poly V c} {s₀ : E}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = value P x) :
    ∀ᶠ s in 𝓝 s₀, ∀ hs : s ∈ V, joint c E F s = (fibre ⟨s, hs⟩ P : Series c) := by
  filter_upwards [h.curry_nhds] with s near hs
  rw [Submersion.Formal.joint_slice]
  exact base_eq_coe (near.mono fun y hy ↦ hy.trans (value_of_mem P hs))

omit [FiniteDimensional ℝ E] in
/-- A function that vanishes near `(s₀, 0)` has zero Taylor series along the zero section near
`s₀`. -/
private theorem joint_eq_zero {F : Smooth (Coord c × E)} {s₀ : E}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = 0) :
    ∀ᶠ s in 𝓝 s₀, joint c E F s = 0 := by
  filter_upwards [h.curry_nhds] with s near
  rw [Submersion.Formal.joint_slice, ← map_zero (base c)]
  exact Submersion.Formal.base_near near

omit [FiniteDimensional ℝ E] in
/-- The value of a sum of products of smooth functions. -/
private theorem sum_mul_val {n : ℕ} (F G : Fin n → Smooth (Coord c × E)) (x : Coord c × E) :
    (∑ j, F j * G j).val x = ∑ j, (F j).val x * (G j).val x :=
  map_sum ((Pi.evalRingHom (fun _ : Coord c × E ↦ ℝ) x).comp
    (Submersion.smoothRing (Coord c × E)).subtype) _ _

omit [FiniteDimensional ℝ E] in
/-- The Taylor series of a sum of products of smooth functions. -/
private theorem joint_sum_mul {n : ℕ} (F G : Fin n → Smooth (Coord c × E)) (s : E) :
    joint c E (∑ j, F j * G j) s = ∑ j, joint c E (F j) s * joint c E (G j) s := by
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrFun (map_mul _ _ _) s

/-- The Borel lemma with parameters near an arbitrary parameter `p`. -/
private theorem realize_at {U : Set E} {p : E} (hU : U ∈ 𝓝 p) {B : E → Series c}
    (reg : Regular U B) : ∃ G : Smooth (Coord c × E), joint c E G =ᶠ[𝓝 p] B := by
  have shift : Tendsto (fun t : E ↦ p + t) (𝓝 0) (𝓝 p) := by
    simpa using (continuous_const_add p).tendsto 0
  have back : Tendsto (fun s : E ↦ s - p) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_sub_right p).tendsto p
  have reg' : Regular ((fun t : E ↦ p + t) ⁻¹' U) fun t ↦ B (p + t) := fun k ↦
    (reg k).comp (contDiff_const.add contDiff_id).contDiffOn fun _ h ↦ h
  obtain ⟨G, hG⟩ := Submersion.Formal.realize (shift hU) reg'
  have smooth : ContDiff ℝ ∞ fun x : Coord c × E ↦ (x.1, x.2 - p) := by fun_prop
  refine ⟨Submersion.pull _ smooth G, ?_⟩
  filter_upwards [back.eventually hG] with s hs
  rw [Submersion.Formal.joint_slice]
  refine (Submersion.Formal.joint_slice G (s - p)).symm.trans (hs.trans ?_)
  rw [add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- A vector of smooth functions whose Taylor series at `y = 0` vanish for all `s` in an open set
`U` is flat along the zero section over `U`. -/
private theorem flatAlong_of_joint {n : ℕ} {F : Fin n → Smooth (Coord c × E)} {U : Set E}
    (op : IsOpen U) (h : ∀ i, ∀ s ∈ U, joint c E (F i) s = 0) :
    FlatAlong {x : E × Coord c | x.1 ∈ U ∧ x.2 = 0} fun x i ↦ (F i).val (x.2, x.1) := by
  rintro x ⟨hx, zero⟩ j
  let L : E × Coord c →L[ℝ] Coord c × E :=
    (ContinuousLinearMap.snd ℝ E (Coord c)).prod (ContinuousLinearMap.fst ℝ E (Coord c))
  have smooth (i) : ContDiff ℝ ∞ ((F i).val ∘ L) :=
    (Submersion.Formal.smooth (F i)).comp L.contDiff
  have flat (i) : iteratedFDeriv ℝ j ((F i).val ∘ L) x = 0 := by
    rw [L.iteratedFDeriv_comp_right (Submersion.Formal.smooth (F i)) x (by simp),
      (Submersion.Formal.joint_zero_iff op).mp (h i) (L x) ⟨⟨mem_univ _, hx⟩, zero⟩]
    rfl
  ext v i
  have entry := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    i).iteratedFDeriv_comp_left (x := x) (i := j) (contDiff_pi.mpr smooth).contDiffAt (by simp)
  exact (congrArg (· v) entry).symm.trans (congrArg (· v) (flat i))

/-! ### The correction -/

omit [FiniteDimensional ℝ E] in
/-- The values of the image of `N` are annihilated by the values of `M` when the kernel of `M` over
the polynomials with smooth coefficients is generated by `N`. -/
private theorem valueMatrix_mulVec_mulVec {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (ex : Function.Exact N.mulVec M.mulVec)
    {x : E × Coord c} (hx : x.1 ∈ V) (v : Fin e → ℝ) :
    valueMatrix M x *ᵥ (valueMatrix N x *ᵥ v) = 0 := by
  classical
  have zero : M * N = 0 := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec, ex.apply_apply_eq_zero, Matrix.zero_mulVec]
  have value_zero : valueMatrix (0 : Matrix (Fin a) (Fin e) (Poly V c)) x = 0 := by
    ext i j
    simp [valueMatrix, value_of_mem _ hx]
  rw [Matrix.mulVec_mulVec, ← valueMatrix_mul _ _ hx, zero, value_zero, Matrix.zero_mulVec]

/-- Let `N` and `M` be exact over the polynomials with smooth coefficients, over every open set of
parameters. A cycle of germs at the zero section is a boundary up to a cycle that is flat along the
zero section. -/
theorem exists_flat_correction_of_exact {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : ∀ (V' : Opens E) (le : V' ≤ V),
      Function.Exact (N.map (shrink le)).mulVec (M.map (shrink le)).mulVec) (s₀ : V)
    {z : E × Coord c → Fin b → ℝ} (hz : SmoothNear z ((s₀ : E), 0))
    (cycle : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ z x = 0) :
    ∃ (w : E × Coord c → Fin e → ℝ) (z' : E × Coord c → Fin b → ℝ),
      SmoothNear w ((s₀ : E), 0) ∧ ContDiff ℝ ∞ z' ∧ FlatAlong {x | x.2 = 0} z' ∧
        (∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z' x = 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), z x = valueMatrix N x *ᵥ w x + z' x := by
  -- globally smooth functions that agree with `z`, `M` and `N` near `(s₀, 0)`
  choose Z hZ using fun j ↦ exists_smooth_swap (SmoothNear.pi_iff.mp hz j)
  choose A hA using fun i j ↦ exists_smooth_swap (smoothNear_value (M i j) s₀ 0)
  choose B hB using fun i j ↦ exists_smooth_swap (smoothNear_value (N i j) s₀ 0)
  -- the Taylor series of `z` form a cycle at the parameters in a neighborhood `V'` of `s₀`
  have formal_cycle : ∀ᶠ s in 𝓝 (s₀ : E), ∀ i,
      ∑ j, joint c E (A i j) s * joint c E (Z j) s = 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    have zero : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), (∑ j, A i j * Z j).val (x.2, x.1) = 0 := by
      filter_upwards [eventually_all.mpr hZ, eventually_all.mpr (hA i), cycle] with x h₁ h₂ h₃
      rw [sum_mul_val]
      simp only [h₁, h₂]
      exact congrFun h₃ i
    filter_upwards [joint_eq_zero zero] with s hs
    rwa [joint_sum_mul] at hs
  obtain ⟨O', sub', op', mem'⟩ := mem_nhds_iff.mp (((V.isOpen.eventually_mem s₀.2).and
    formal_cycle).and (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      joint_eq_fibre (hA i j)))
  let V' : Opens E := ⟨O', op'⟩
  have le : V' ≤ V := fun s hs ↦ (sub' hs).1.1
  have hMs : Homogeneous w₀ w₁ (M.map (shrink le)) := hM.map _
  have hNs : Homogeneous w₁ w₂ (N.map (shrink le)) := hN.map _
  obtain ⟨W, regular, solves⟩ := exists_formal_solution hMs hNs (ex V' le)
    (fun j ↦ Submersion.Formal.joint_regular (Z j) V') fun s ↦ funext fun i ↦ by
      rw [map_fibre_shrink]
      have := (sub' s.2).1.2 i
      simp only [(sub' s.2).2 _ _ (le s.2)] at this
      exact this
  choose G hG using fun j ↦ realize_at (op'.mem_nhds mem') (regular j)
  let R (i : Fin b) : Smooth (Coord c × E) := Z i - ∑ j, B i j * G j
  -- so the Taylor series of `z - N w` vanish
  have formal_zero : ∀ᶠ s in 𝓝 (s₀ : E), ∀ i, joint c E (R i) s = 0 := by
    filter_upwards [op'.mem_nhds mem', eventually_all.mpr hG,
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ joint_eq_fibre (hB i j)]
      with s hs h₂ h₄ i
    have solved := congrFun (solves ⟨s, hs⟩) i
    rw [map_fibre_shrink] at solved
    have sum : ∑ j, joint c E (B i j) s * joint c E (G j) s = joint c E (Z i) s := by
      simp only [h₂, h₄ _ _ (le hs)]
      exact solved
    have split : joint c E (R i) s =
        joint c E (Z i) s - joint c E (∑ j, B i j * G j) s := congrFun (map_sub _ _ _) s
    rw [split, joint_sum_mul, sum, sub_self]
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp formal_zero
  let w : E × Coord c → Fin e → ℝ := fun x j ↦ (G j).val (x.2, x.1)
  let ρ : E × Coord c → Fin b → ℝ := fun x i ↦ (R i).val (x.2, x.1)
  have swap : ContDiff ℝ ∞ fun x : E × Coord c ↦ (x.2, x.1) := contDiff_snd.prodMk contDiff_fst
  have sw : ContDiff ℝ ∞ w := contDiff_pi.mpr fun j ↦ (Submersion.Formal.smooth (G j)).comp swap
  have sρ : ContDiff ℝ ∞ ρ := contDiff_pi.mpr fun i ↦ (Submersion.Formal.smooth (R i)).comp swap
  have flat : FlatAlong {x | x.1 ∈ U ∧ x.2 = 0} ρ := flatAlong_of_joint op fun i s hs ↦ sub hs i
  have split : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), z x = valueMatrix N x *ᵥ w x + ρ x := by
    filter_upwards [eventually_all.mpr hZ, eventually_all.mpr fun i ↦ eventually_all.mpr (hB i)]
      with x h₁ h₂
    funext i
    have val : ρ x i = (Z i).val (x.2, x.1) -
        ∑ j, (B i j).val (x.2, x.1) * (G j).val (x.2, x.1) :=
      congrArg ((Z i).val (x.2, x.1) - ·) (sum_mul_val _ _ _)
    rw [Pi.add_apply, val, h₁]
    simp only [h₂]
    exact (add_sub_cancel _ _).symm
  have exact : Function.Exact N.mulVec M.mulVec := by
    have id {m n : ℕ} (K : Matrix (Fin m) (Fin n) (Poly V c)) : K.map (shrink le_rfl) = K :=
      Matrix.ext fun i j ↦ fibre_ext fun s ↦ fibre_shrink le_rfl s (K i j)
    simpa only [id] using ex V le_rfl
  have cycle' : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ ρ x = 0 := by
    filter_upwards [split, cycle, (isOpen_tube V c).mem_nhds s₀.2] with x h₁ h₂ hx
    rwa [h₁, Matrix.mulVec_add, valueMatrix_mulVec_mulVec exact hx, zero_add] at h₂
  -- cut the difference off to a neighborhood where it is a flat cycle
  obtain ⟨O, subO, opO, memO⟩ :=
    mem_nhds_iff.mp (inter_mem ((op.preimage continuous_fst).mem_nhds mem) cycle')
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (opO.mem_nhds memO)
  obtain ⟨smooth, flat'⟩ := Submersion.Division.flat_cutoff (S := {x | x.2 = 0}) opO supp sχ
    sρ.contDiffOn fun x hx ↦ flat x ⟨(subO hx.1).1, hx.2⟩
  refine ⟨w, _, .of_contDiff sw, smooth, flat', fun x _ ↦ ?_, ?_⟩
  · by_cases hx : x ∈ O
    · rw [Matrix.mulVec_smul, (subO hx).2, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (supp h), zero_smul, Matrix.mulVec_zero]
  · filter_upwards [split, one] with x h₁ h₂
    rw [h₂, one_smul]
    exact h₁

/-- Let `N` and `M` be exact in every fibre, and let `N` satisfy (H-real). A cycle of germs at the
zero section is a boundary up to a cycle that is flat along the zero section. -/
theorem exists_flat_correction {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : ∀ s : V, Function.Exact (N.map (fibre s)).mulVec (M.map (fibre s)).mulVec)
    (hr : HReal w₂ N) (s₀ : V) {z : E × Coord c → Fin b → ℝ}
    (hz : SmoothNear z ((s₀ : E), 0))
    (cycle : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ z x = 0) :
    ∃ (w : E × Coord c → Fin e → ℝ) (z' : E × Coord c → Fin b → ℝ),
      SmoothNear w ((s₀ : E), 0) ∧ ContDiff ℝ ∞ z' ∧ FlatAlong {x | x.2 = 0} z' ∧
        (∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z' x = 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), z x = valueMatrix N x *ᵥ w x + z' x := by
  refine exists_flat_correction_of_exact hM hN (fun V' le ↦ ?_) s₀ hz cycle
  refine exact_of_forall_fibre (hN.map _) (hr.shrink le) fun s ↦ ?_
  rw [map_fibre_shrink, map_fibre_shrink]
  exact ex _

end Resolution
