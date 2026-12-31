module

public import Resolution.Analysis.Completion
public import Resolution.Analysis.Hadamard
public import Submersion.Formal.Borel
public import Mathlib.Analysis.Analytic.Polynomial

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
open Submersion (Smooth smoothRing)
open Submersion.Formal (Series base joint Regular)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-! ### Power series one weight at a time -/

omit [FiniteDimensional ℝ E] in
/-- Let `N` and `M` be exact over the polynomials with smooth coefficients. Power series with smooth
coefficients that are annihilated by the fibres of `M` are images under the fibres of `N` of power
series with smooth coefficients. -/
private theorem exists_formal_solution {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : Function.Exact N.mulVec M.mulVec) {Z : Fin b → E → Series c}
    (reg : ∀ j, Regular (V : Set E) (Z j))
    (cycle : ∀ s : V, completion (M.map (fibre s)) *ᵥ (fun j ↦ Z j s) = 0) :
    ∃ W : Fin e → E → Series c, (∀ j, Regular (V : Set E) (W j)) ∧
      ∀ s : V, completion (N.map (fibre s)) *ᵥ (fun j ↦ W j s) = fun j ↦ Z j s := by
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
  refine ⟨W, hg, fun s ↦ seriesSlot_ext w₁ fun D ↦ ?_⟩
  rw [seriesSlot_mulVec (hNs s), slots, ← extract_mulVec (hNs s), ← fibre_mulVec, hU, value,
    extract_assemble]

/-! ### Taylor series along the zero section

The normal variable comes first in `Smooth (Coord c × E)`, and `joint c E F s` is the Taylor series
at `y = 0` of `F (y, s)`. -/

/-- The Taylor series at the origin of a function that is given by a polynomial near the origin is
this polynomial. -/
private theorem base_eq_coe {f : Smooth (Coord c)} {p : MvPolynomial (Fin c) ℝ}
    (h : ∀ᶠ y in 𝓝 (0 : Coord c), f.val y = eval y p) : base c f = (p : Series c) := by
  let φ : MvPolynomial (Fin c) ℝ →+* Smooth (Coord c) :=
    (RingHom.pi fun y : Coord c ↦ eval y).codRestrict (smoothRing (Coord c)) fun p ↦
      show ContDiff ℝ ∞ (eval · p) from (AnalyticOnNhd.eval_mvPolynomial p).contDiff
  have same : (base c).comp φ = coeToMvPowerSeries.ringHom := by
    refine ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · exact (Submersion.Formal.expand_scalar _ _ _ r fun y ↦ eval_C r).trans (coe_C r).symm
    · have coordinate : φ (X i) = Submersion.Formal.coordinate i :=
        Subtype.ext (funext fun y ↦ eval_X i)
      exact (congrArg _ coordinate).trans
        ((Submersion.Formal.coordinate_taylor i).trans (coe_X i).symm)
  exact (Submersion.Formal.base_near (g := φ p) h).trans (DFunLike.congr_fun same p)

/-- A function smooth near `(s₀, 0)` agrees near this point with a globally smooth function, here
written with the normal variable first. -/
theorem exists_smooth_swap {f : E × Coord c → ℝ} {s₀ : E} (h : SmoothNear f (s₀, 0)) :
    ∃ F : Smooth (Coord c × E), ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = f x := by
  obtain ⟨g, hg, eq⟩ := h.exists_contDiff
  exact ⟨⟨fun x ↦ g (x.2, x.1), show ContDiff ℝ ∞ fun x : Coord c × E ↦ g (x.2, x.1) from
    hg.comp (contDiff_snd.prodMk contDiff_fst)⟩, eq⟩

omit [FiniteDimensional ℝ E] in
/-- The Taylor series along the zero section of the function defined by a polynomial with smooth
coefficients are the fibres of the polynomial. -/
theorem joint_eq_fibre {F : Smooth (Coord c × E)} {P : Poly V c} {s₀ : E}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), F.val (x.2, x.1) = value P x) :
    ∀ᶠ s in 𝓝 s₀, ∀ hs : s ∈ V, joint c E F s = (fibre ⟨s, hs⟩ P : Series c) := by
  filter_upwards [h.curry_nhds] with s near hs
  rw [Submersion.Formal.joint_slice]
  exact base_eq_coe (near.mono fun y hy ↦ hy.trans (value_of_mem P hs))

/-- Let `M z = u` near `(s, 0)` for smooth vector functions `z` and `u`. Then the fibre of `M` at
`s` maps the Taylor series of `z` at `(s, 0)` in the normal variables to that of `u`. -/
private theorem completion_mulVec_joint {M : Matrix (Fin a) (Fin b) (Poly V c)} (s : V)
    {z : Fin b → Smooth (Coord c × E)} {u : Fin a → Smooth (Coord c × E)}
    (h : ∀ᶠ x in 𝓝 ((s : E), (0 : Coord c)),
      valueMatrix M x *ᵥ (fun j ↦ (z j).val (x.2, x.1)) = fun i ↦ (u i).val (x.2, x.1)) :
    completion (M.map (fibre s)) *ᵥ (fun j ↦ joint c E (z j) s) = fun i ↦ joint c E (u i) s := by
  funext i
  -- globally smooth functions that agree with the entries of `M` near `(s, 0)`
  choose A hA using fun j ↦ exists_smooth_swap (smoothNear_value (M i j) s 0)
  calc ∑ j, (fibre s (M i j) : Series c) * joint c E (z j) s
      = joint c E (∑ j, A j * z j) s := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Pi.mul_apply, (joint_eq_fibre (hA j)).self_of_nhds s.2]
    _ = joint c E (u i) s := by
        rw [Submersion.Formal.joint_slice, Submersion.Formal.joint_slice]
        refine Submersion.Formal.base_near ?_
        filter_upwards [h.curry_nhds.self_of_nhds,
          (eventually_all.mpr hA).curry_nhds.self_of_nhds] with y h₁ h₂
        refine Eq.trans ?_ (congrFun h₁ i)
        refine (map_sum ((Pi.evalRingHom (fun _ : Coord c × E ↦ ℝ) (y, (s : E))).comp
          (smoothRing (Coord c × E)).subtype) _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        exact congrArg (· * (z j).val (y, s)) (h₂ j)

/-- The Borel lemma with parameters near an arbitrary parameter `p`. -/
theorem realize_at {U : Set E} {p : E} (hU : U ∈ 𝓝 p) {B : E → Series c}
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
theorem flatAlong_of_joint {n : ℕ} {F : Fin n → Smooth (Coord c × E)} {U : Set E}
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

/-- A cycle that is smooth on an open set `O`, and flat along the part of `S` in `O`, agrees near
each point of `O` with a globally smooth cycle that is flat along `S`. -/
theorem exists_global_cycle {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {M : X → Matrix (Fin a) (Fin b) ℝ} {z : X → Fin b → ℝ} {O S : Set X}
    (op : IsOpen O) {p : X} (hp : p ∈ O) (smooth : ContDiffOn ℝ ∞ z O)
    (flat : FlatAlong (O ∩ S) z) (cycle : ∀ x ∈ O, M x *ᵥ z x = 0) :
    ∃ z' : X → Fin b → ℝ, ContDiff ℝ ∞ z' ∧ FlatAlong S z' ∧ (∀ x, M x *ᵥ z' x = 0) ∧
      ∀ᶠ x in 𝓝 p, z' x = z x := by
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (op.mem_nhds hp)
  obtain ⟨smooth', flat'⟩ := Submersion.Division.flat_cutoff op supp sχ smooth flat
  refine ⟨_, smooth', flat', fun x ↦ ?_, one.mono fun x hx ↦ by rw [hx, one_smul]⟩
  by_cases hx : x ∈ O
  · rw [Matrix.mulVec_smul, cycle x hx, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (supp h), zero_smul, Matrix.mulVec_zero]

/-- Let `N` and `M` be exact over the polynomials with smooth coefficients. A cycle of germs at the
zero section is a boundary up to a cycle that is flat along the zero section. -/
theorem exists_flat_correction {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : Function.Exact N.mulVec M.mulVec) (s₀ : V)
    {z : E × Coord c → Fin b → ℝ} (hz : SmoothNear z ((s₀ : E), 0))
    (cycle : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ z x = 0) :
    ∃ (w : E × Coord c → Fin e → ℝ) (z' : E × Coord c → Fin b → ℝ),
      SmoothNear w ((s₀ : E), 0) ∧ ContDiff ℝ ∞ z' ∧ FlatAlong {x | x.2 = 0} z' ∧
        (∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z' x = 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), z x = valueMatrix N x *ᵥ w x + z' x := by
  -- `ζ` is a globally smooth cycle that agrees with `z` near `(s₀, 0)`
  obtain ⟨O, sub, op, mem⟩ := mem_nhds_iff.mp (hz.and cycle)
  obtain ⟨ζ, sζ, -, cζ, eζ⟩ := exists_global_cycle (M := valueMatrix M) (S := ∅) op mem
    (fun x hx ↦ (sub hx).1.contDiffWithinAt) (fun x hx ↦ absurd hx.2 (notMem_empty x))
    fun x hx ↦ (sub hx).2
  let Z (j : Fin b) : Smooth (Coord c × E) := ⟨fun x ↦ ζ (x.2, x.1) j,
    (contDiff_pi.mp sζ j).comp (contDiff_snd.prodMk contDiff_fst)⟩
  -- its Taylor series are the images of power series with smooth coefficients
  obtain ⟨W, regular, solves⟩ := exists_formal_solution hM hN ex
    (fun j ↦ Submersion.Formal.joint_regular (Z j) V) fun s ↦
      (completion_mulVec_joint (u := 0) s (.of_forall cζ)).trans
        (funext fun _ ↦ congrFun (map_zero (joint c E)) s)
  choose G hG using fun j ↦ realize_at (V.isOpen.mem_nhds s₀.2) (regular j)
  let w (x : E × Coord c) (j : Fin e) : ℝ := (G j).val (x.2, x.1)
  have swap : ContDiff ℝ ∞ fun x : E × Coord c ↦ (x.2, x.1) := contDiff_snd.prodMk contDiff_fst
  have sw : ContDiff ℝ ∞ w := contDiff_pi.mpr fun j ↦ (Submersion.Formal.smooth (G j)).comp swap
  -- `H` is a globally smooth function that agrees with `N w` near `(s₀, 0)`
  choose H hH using fun i ↦ exists_smooth_swap (SmoothNear.pi_iff.mp
    ((smoothMatrix_valueMatrix N s₀ 0).mulVec (.of_contDiff sw)) i)
  have image : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)),
      valueMatrix N x *ᵥ w x = fun i ↦ (H i).val (x.2, x.1) :=
    (eventually_all.mpr hH).mono fun x hx ↦ funext fun i ↦ (hx i).symm
  let ρ (x : E × Coord c) (i : Fin b) : ℝ := (Z i - H i).val (x.2, x.1)
  have sρ : ContDiff ℝ ∞ ρ := contDiff_pi.mpr fun i ↦
    (Submersion.Formal.smooth (Z i - H i)).comp swap
  -- so the Taylor series of the difference `ρ` vanish near `s₀`
  have zero : ∀ᶠ s in 𝓝 (s₀ : E), ∀ i, joint c E (Z i - H i) s = 0 := by
    have line : Tendsto (fun s : E ↦ (s, (0 : Coord c))) (𝓝 (s₀ : E)) (𝓝 ((s₀ : E), 0)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [V.isOpen.mem_nhds s₀.2, eventually_all.mpr hG,
      line.eventually image.eventually_nhds] with s hs eG near i
    have series := completion_mulVec_joint (z := G) ⟨s, hs⟩ near
    simp only [eG] at series
    rw [map_sub, Pi.sub_apply, ← congrFun series i, congrFun (solves ⟨s, hs⟩) i, sub_self]
  obtain ⟨U, subU, opU, memU⟩ := mem_nhds_iff.mp zero
  have flat : FlatAlong {x | x.1 ∈ U ∧ x.2 = 0} ρ := flatAlong_of_joint opU fun i s hs ↦ subU hs i
  have split : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), z x = valueMatrix N x *ᵥ w x + ρ x := by
    filter_upwards [eζ, image] with x h₁ h₂
    rw [h₂, ← h₁]
    exact funext fun i ↦ (add_sub_cancel _ _).symm
  have cycle' : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ ρ x = 0 := by
    filter_upwards [split, cycle, (isOpen_tube V c).mem_nhds s₀.2] with x h₁ h₂ hx
    rwa [h₁, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      valueMatrix_mul_eq_zero (mul_eq_zero_of_exact_mulVec ex) hx, Matrix.zero_mulVec,
      zero_add] at h₂
  obtain ⟨O', sub', op', mem'⟩ :=
    mem_nhds_iff.mp (inter_mem ((opU.preimage continuous_fst).mem_nhds memU) cycle')
  obtain ⟨z', sz', fz', cz', ez'⟩ := exists_global_cycle (M := valueMatrix M) (S := {x | x.2 = 0})
    op' mem' sρ.contDiffOn (fun x hx ↦ flat x ⟨(sub' hx.1).1, hx.2⟩) fun x hx ↦ (sub' hx).2
  refine ⟨w, z', .of_contDiff sw, sz', fz', fun x _ ↦ cz' x, ?_⟩
  filter_upwards [split, ez'] with x h₁ h₂
  rw [h₂, h₁]

end Resolution
