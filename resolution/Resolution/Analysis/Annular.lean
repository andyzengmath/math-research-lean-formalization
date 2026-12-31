module

public import Resolution.Analysis.Completion
public import Resolution.Analysis.Correction
public import Resolution.Analysis.Sphere
public import Resolution.Relative

/-!
# From an annulus to the zero section

Two homogeneous matrices that are exact over the formal power series in the normal variables, and on
smooth germs over an annulus, are exact on smooth germs on the whole tube. A normally flat cycle has
locally a normally flat primitive. This is Theorem 6.14 of the paper.

The ranks of the matrices may vary on the normal sphere. Homogeneity reduces the assertion to the
points of the unit sphere, and it also supplies the dependence of the primitives on the radius.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a b c e : ℕ}
  {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-! ### Normally flat functions -/

/-- A function on the tube is normally flat near `p` if at the points of the zero section near `p`
all its derivatives in the normal directions vanish, including the value. -/
def NormallyFlatNear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × Coord c → F)
    (p : E × Coord c) : Prop :=
  ∀ᶠ x in 𝓝 p, x.2 = 0 → ∀ n : ℕ, iteratedFDeriv ℝ n (fun y : Coord c ↦ f (x.1, y)) 0 = 0

/-- All derivatives of a normally flat smooth function vanish along the zero section, also those in
the directions of the parameters. -/
theorem NormallyFlatNear.exists_flatAlong [FiniteDimensional ℝ E] {n : ℕ}
    {z : E × Coord c → Fin n → ℝ} {s₀ : E} (hz : SmoothNear z (s₀, 0))
    (flat : NormallyFlatNear z (s₀, 0)) :
    ∃ O : Set (E × Coord c), IsOpen O ∧ (s₀, 0) ∈ O ∧ ContDiffOn ℝ ∞ z O ∧
      FlatAlong (O ∩ {x | x.2 = 0}) z := by
  choose Z hZ using fun i ↦ exists_smooth_swap (SmoothNear.pi_iff.mp hz i)
  have agree := eventually_all.mpr hZ
  -- the Taylor series of the components of `z` at the points of the zero section vanish
  have jets : ∀ᶠ s in 𝓝 s₀, ∀ i, Submersion.Formal.joint c E (Z i) s = 0 := by
    filter_upwards [agree.curry_nhds, flat.curry_nhds, hz.curry_nhds] with s near hs smooth i
    rw [Submersion.Formal.joint_slice, Submersion.Formal.base_zero_iff]
    rintro _ rfl j
    have eq : (Submersion.slice s (Z i)).val =ᶠ[𝓝 0] fun y ↦ z (s, y) i :=
      near.mono fun y hy ↦ hy i
    have at_zero : ContDiffAt ℝ ∞ (fun y : Coord c ↦ z (s, y)) 0 :=
      smooth.self_of_nhds.comp (0 : Coord c) (contDiffAt_const.prodMk contDiffAt_id)
    have entry := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      i).iteratedFDeriv_comp_left at_zero (i := j) (by simp)
    rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
    refine entry.trans ?_
    rw [hs.self_of_nhds rfl j]
    ext v
    simp
  obtain ⟨U, subU, opU, memU⟩ := mem_nhds_iff.mp jets
  have flatZ := flatAlong_of_joint opU (F := Z) fun i s hs ↦ subU hs i
  obtain ⟨O, subO, opO, memO⟩ := mem_nhds_iff.mp
    ((hz.and agree.eventually_nhds).and ((opU.preimage continuous_fst).mem_nhds memU))
  refine ⟨O, opO, memO, fun x hx ↦ (subO hx).1.1.contDiffWithinAt, fun x hx j ↦ ?_⟩
  have eq : z =ᶠ[𝓝 x] fun x i ↦ (Z i).val (x.2, x.1) :=
    (subO hx.1).1.2.mono fun y hy ↦ funext fun i ↦ (hy i).symm
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact flatZ x ⟨(subO hx.1).2, hx.2⟩ j

/-- A smooth function that is flat along the zero section is normally flat near every point. -/
theorem normallyFlatNear_of_flatAlong {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E × Coord c → F} (hw : ContDiff ℝ ∞ w) (flat : FlatAlong {x | x.2 = 0} w)
    (p : E × Coord c) : NormallyFlatNear w p := by
  refine .of_forall fun x _ n ↦ ?_
  have line : ContDiff ℝ ∞ fun y : Coord c ↦ (x.1, y) := contDiff_const.prodMk contDiff_id
  refine flatAlong_comp (T := {0}) (q := fun y : Coord c ↦ (x.1, y)) flat hw line ?_ 0 rfl n
  rintro _ rfl
  rfl

/-! ### The zero section -/

/-- Let two homogeneous matrices be exact over the polynomials with smooth coefficients, and on
smooth germs at the points of the unit normal sphere over `s₀`. Then they are exact on smooth germs
at the point `(s₀, 0)` of the zero section. -/
theorem exactNear_zero_of_sphere [FiniteDimensional ℝ E] {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : Function.Exact N.mulVec M.mulVec) (s₀ : V)
    (sphere : ∀ y : Coord c, radius y = 1 →
      ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), y)) :
    ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), 0) := by
  intro z hz cycle
  obtain ⟨w, z', hw, hz', flat, cycle', eq⟩ := exists_flat_correction hM hN ex s₀ hz cycle
  obtain ⟨w', hw', -, eq'⟩ := exists_flatAlong_primitive hM hN s₀ sphere hz' flat cycle'
  refine ⟨fun x ↦ w x + w' x, hw.add (.of_contDiff hw'), ?_⟩
  filter_upwards [eq, eq'] with x h h'
  rw [Matrix.mulVec_add, h', h]

/-- Let two homogeneous matrices be exact on smooth germs at the points of the unit normal sphere
over `s₀`. Near the zero section over `s₀`, a normally flat cycle has a normally flat primitive. -/
theorem exists_normallyFlat_primitive [FiniteDimensional ℝ E]
    {M : Matrix (Fin a) (Fin b) (Poly V c)} {N : Matrix (Fin b) (Fin e) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N) (s₀ : V)
    (sphere : ∀ y : Coord c, radius y = 1 →
      ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), y))
    {z : E × Coord c → Fin b → ℝ} (hz : SmoothNear z ((s₀ : E), 0))
    (flat : NormallyFlatNear z ((s₀ : E), 0))
    (cycle : ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix M x *ᵥ z x = 0) :
    ∃ w : E × Coord c → Fin e → ℝ, SmoothNear w ((s₀ : E), 0) ∧
      NormallyFlatNear w ((s₀ : E), 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix N x *ᵥ w x = z x := by
  obtain ⟨O, opO, memO, smooth, flatO⟩ := flat.exists_flatAlong hz
  obtain ⟨O', sub, op', mem'⟩ := mem_nhds_iff.mp (inter_mem (opO.mem_nhds memO) cycle)
  obtain ⟨z', sz', fz', cz', ez'⟩ := exists_global_cycle (M := valueMatrix M) op' mem'
    (smooth.mono fun x hx ↦ (sub hx).1) (fun x hx ↦ flatO x ⟨(sub hx.1).1, hx.2⟩) fun x hx ↦
      (sub hx).2
  obtain ⟨w, sw, fw, eq⟩ := exists_flatAlong_primitive hM hN s₀ sphere sz' fz' fun x _ ↦ cz' x
  refine ⟨w, .of_contDiff sw, normallyFlatNear_of_flatAlong sw fw _, ?_⟩
  filter_upwards [eq, ez'] with x h₁ h₂ using h₁.trans h₂

/-! ### Annular realization -/

/-- **Annular realization.** Let `N` and `M` be composable homogeneous matrices of polynomials in
the normal variables whose coefficients are smooth functions on `V`. Suppose that they are exact
over the formal power series in the normal variables with coefficients in the smooth functions on
`V`, and that they are exact on smooth germs at the points of the annulus `1/4 < |y| < 4` over `V`.
Then they are exact on smooth germs at every point of the tube over `V`, and every normally flat
cycle has locally a normally flat primitive.

The condition that the composite vanishes is part of the exactness over the formal power series. -/
theorem annular_realization [FiniteDimensional ℝ E] {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (formal : Function.Exact (completion N).mulVec (completion M).mulVec)
    (annulus : ∀ (s : V) (y : Coord c), 1 / 4 < radius y → radius y < 4 →
      Function.Exact (N.map (toGerm s y)).mulVec (M.map (toGerm s y)).mulVec)
    (s : V) (y : Coord c) :
    Function.Exact (N.map (toGerm s y)).mulVec (M.map (toGerm s y)).mulVec ∧
      ∀ z : E × Coord c → Fin b → ℝ, SmoothNear z ((s : E), y) →
        NormallyFlatNear z ((s : E), y) →
          (∀ᶠ x in 𝓝 ((s : E), y), valueMatrix M x *ᵥ z x = 0) →
            ∃ w : E × Coord c → Fin e → ℝ, SmoothNear w ((s : E), y) ∧
              NormallyFlatNear w ((s : E), y) ∧
                ∀ᶠ x in 𝓝 ((s : E), y), valueMatrix N x *ᵥ w x = z x := by
  have poly := (exact_completion_iff hM hN).mp formal
  have zero : M * N = 0 := mul_eq_zero_of_exact_mulVec poly
  have sphere (y : Coord c) (hy : radius y = 1) :
      ExactNear (valueMatrix M) (valueMatrix N) ((s : E), y) :=
    (exact_toGerm_iff.mp (annulus s y (by rw [hy]; norm_num) (by rw [hy]; norm_num))).2
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨exact_toGerm_of_exactNear zero (exactNear_zero_of_sphere hM hN poly s sphere),
      fun z hz flat cycle ↦ exists_normallyFlat_primitive hM hN s sphere hz flat cycle⟩
  · have ne : radius y ≠ 0 := fun h ↦ hy (radius_eq_zero.mp h)
    have near : ExactNear (valueMatrix M) (valueMatrix N) ((s : E), y) :=
      .of_smul hM hN (inv_ne_zero ne) (sphere _ (radius_inv_smul hy))
    refine ⟨exact_toGerm_of_exactNear zero near, fun z hz _ cycle ↦ ?_⟩
    obtain ⟨w, hw, eq⟩ := near z hz cycle
    -- there are no points of the zero section near `(s, y)`
    have off : ∀ᶠ x : E × Coord c in 𝓝 ((s : E), y), x.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne hy
    exact ⟨w, hw, off.mono fun x hx h ↦ absurd h hx, eq⟩

/-- Let a complex of graded free modules be exact in every fibre. If it is exact at `Fᵢ₊₁` on smooth
germs over the annulus `1/4 < |y| < 4`, then it is exact at `Fᵢ₊₁` on smooth germs at every point of
the tube. -/
theorem GradedComplex.exact_toGerm_of_annulus [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {i : ℕ}
    (annulus : ∀ (s : V) (y : Coord c), 1 / 4 < radius y → radius y < 4 →
      Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec)
    (s : V) (y : Coord c) :
    Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec
      ((K.d i).map (toGerm s y)).mulVec :=
  (annular_realization (K.homogeneous i) (K.homogeneous (i + 1))
    (exact_completion_of_fibre (K.homogeneous i) (K.homogeneous (i + 1)) (K.hreal ex (i + 1))
      fun s ↦ ex s i) annulus s y).1

end Resolution
