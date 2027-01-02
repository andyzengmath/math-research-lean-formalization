module

public import Resolution.Flatness.Division

/-!
# Relations between the equations of a graph

Let `F i = f yᵢ - xᵢ` be functions that are affine in the directions of the `yᵢ`, with the common
slope `f`. Where `f` does not vanish, the equations `F i = 0` define a graph, and the space retracts
onto it along straight lines. For coefficients that are divisible by all powers of `f`, integration
along these lines shows that all relations between the `F i` and one further function `m`, which is
constant in the directions of the `yᵢ` and nonzero on a dense set, are combinations of the Koszul
relations.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Resolution

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- Smooth functions `eqs · i` on `X` that are affine in the directions `dir a`, all with the slope
`slope`, which is constant in these directions. -/
structure AffineEquations (X ι : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] where
  /-- The common slope of the functions. -/
  slope : X → ℝ
  /-- The functions, written as one function with values in `ι → ℝ`. -/
  eqs : X → ι → ℝ
  /-- The linear map that gives the directions in which the functions are affine. -/
  dir : (ι → ℝ) →L[ℝ] X
  contDiff_slope : ContDiff ℝ ∞ slope
  contDiff_eqs : ContDiff ℝ ∞ eqs
  slope_add : ∀ p a, slope (p + dir a) = slope p
  eqs_add : ∀ p a, eqs (p + dir a) = eqs p + slope p • a

/-- For finitely many functions `w k` with compact support there is a smooth function `χ` with
compact support such that `χ * w k = w k` for all of them. -/
private theorem exists_common_cutoff [FiniteDimensional ℝ X] {κ : Type*} [Finite κ]
    {w : κ → X → ℝ} (h : ∀ k, HasCompactSupport (w k)) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ k p, χ p * w k p = w k p := by
  obtain ⟨r, pos, sub⟩ := (isCompact_iUnion h).isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : X) := ⟨r, r + 1, pos, lt_add_one r⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun k p ↦ ?_⟩
  by_cases hp : w k p = 0
  · simp [hp]
  · rw [χ.one_of_mem_closedBall (sub (Set.mem_iUnion.mpr ⟨k, subset_tsupport _ hp⟩)), one_mul]

namespace AffineEquations

variable (D : AffineEquations X ι)

/-- The point at the time `τ` on the line from the graph (`τ = 0`) to `p` (`τ = 1`). -/
def move (p : X × ℝ) : X :=
  p.1 + (D.slope p.1)⁻¹ • D.dir ((p.2 - 1) • D.eqs p.1)

/-- The point `D.move p` is displaced from `p.1` in the direction of a multiple of the equations. -/
private theorem move_eq (p : X × ℝ) :
    D.move p = p.1 + D.dir ((p.2 - 1) • (D.slope p.1)⁻¹ • D.eqs p.1) := by
  rw [smul_comm, map_smul, move]

/-- The line from the graph to `p` ends at `p`. -/
private theorem move_one (p : X) : D.move (p, 1) = p := by
  simp [move]

/-- The slope is constant on the lines from the graph. -/
private theorem slope_move (p : X × ℝ) : D.slope (D.move p) = D.slope p.1 := by
  rw [move_eq, D.slope_add]

/-- Where the slope is nonzero, the equations are linear in the time on the lines from the graph. -/
private theorem eqs_move {p : X × ℝ} (hp : D.slope p.1 ≠ 0) :
    D.eqs (D.move p) = p.2 • D.eqs p.1 := by
  rw [move_eq, D.eqs_add, smul_comm, smul_inv_smul₀ hp, sub_smul, one_smul, add_sub_cancel]

/-- The derivative of `w` in the direction `D.dir (Pi.single i 1)`, divided by the slope. Where the
slope is nonzero, this is the derivative with respect to the coordinate `D.eqs · i`. -/
private def partialDeriv [DecidableEq ι] (i : ι) (w : X → ℝ) (p : X) : ℝ :=
  (D.slope p)⁻¹ * fderiv ℝ w p (D.dir (Pi.single i 1))

/-- The mean of `w` with the weight `ρ` on the line from the graph to `p`, cut off by `χ`. -/
private def average (χ : X → ℝ) (ρ : ℝ → ℝ) (w : X → ℝ) (p : X) : ℝ :=
  χ p * ∫ τ in (0 : ℝ)..1, ρ τ * w (D.move (p, τ))

variable {D} {w : X → ℝ}

/-- The composition of `D.move` and a function divisible by all powers of the slope is smooth. -/
private theorem contDiff_comp_move (h : FlatFor D.slope w) : ContDiff ℝ ∞ fun p ↦ w (D.move p) :=
  h.contDiff_comp D.contDiff_slope (D.contDiff_slope.comp contDiff_fst) contDiff_fst
    (D.dir.contDiff.comp ((contDiff_snd.sub contDiff_const).smul
      (D.contDiff_eqs.comp contDiff_fst))) D.slope_move

/-- The partial derivatives are again divisible by all powers of the slope. -/
private theorem flatFor_partialDeriv [DecidableEq ι] (h : FlatFor D.slope w) (i : ι) :
    FlatFor D.slope fun p ↦ D.partialDeriv i w p := by
  simpa [partialDeriv] using ((h.fderiv D.contDiff_slope).clm_comp
    (ContinuousLinearMap.apply ℝ ℝ (D.dir (Pi.single i 1)))).div 1

/-- The means are again divisible by all powers of the slope. -/
private theorem flatFor_average {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (supp : HasCompactSupport χ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h : FlatFor D.slope w) :
    FlatFor D.slope (D.average χ ρ w) where
  support := supp.mul_right
  zero p hp := by simp [average, fun τ ↦ h.zero _ ((D.slope_move (p, τ)).trans hp)]
  smooth k := by
    simpa [average, slope_move, mul_left_comm, ← intervalIntegral.integral_const_mul] using
      hχ.mul (((hρ.comp contDiff_snd).mul (contDiff_comp_move
        (h.div k))).parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1))

/-- The derivative of `w` along a line in the direction `D.dir a`. -/
private theorem hasDerivAt_line (h : FlatFor D.slope w) (p : X) (a : ι → ℝ) (c τ : ℝ) :
    HasDerivAt (fun τ ↦ w (p + D.dir ((τ - c) • a)))
      (fderiv ℝ w (p + D.dir ((τ - c) • a)) (D.dir a)) τ := by
  have line : HasDerivAt (fun τ ↦ p + D.dir ((τ - c) • a)) (D.dir a) τ := by
    simpa using (((hasDerivAt_id τ).sub_const c).smul_const (D.dir a)).const_add p
  exact (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ line

/-- The derivative of `w` along the line from the graph to `p`. -/
private theorem hasDerivAt_move [DecidableEq ι] (h : FlatFor D.slope w) (p : X) (τ : ℝ) :
    HasDerivAt (fun τ ↦ w (D.move (p, τ)))
      (∑ i, D.eqs p i * D.partialDeriv i w (D.move (p, τ))) τ := by
  simp_rw [partialDeriv, slope_move, move_eq]
  refine (hasDerivAt_line h p _ 1 τ).congr_deriv ?_
  conv_lhs => enter [2]; rw [pi_eq_sum_univ' (D.eqs p)]
  simp [Finset.mul_sum, mul_left_comm]

/-- If `φ` is a primitive of `∑ i, D.eqs p i * (ρ * g i)` on the line from the graph to `p`, then
`χ p * (φ 1 - φ 0)` is the combination of the `D.eqs p i` with the means of the `g i`. -/
private theorem sum_eqs_mul_average {χ : X → ℝ} {ρ φ : ℝ → ℝ} {p : X} (hρ : Continuous ρ)
    {g : ι → X → ℝ} (hg : ∀ i, FlatFor D.slope (g i))
    (der : ∀ τ, HasDerivAt φ (∑ i, D.eqs p i * (ρ τ * g i (D.move (p, τ)))) τ) :
    ∑ i, D.eqs p i * D.average χ ρ (g i) p = χ p * (φ 1 - φ 0) := by
  have cont (i) : Continuous fun τ ↦ D.eqs p i * (ρ τ * g i (D.move (p, τ))) :=
    continuous_const.mul (hρ.mul ((contDiff_comp_move (hg i)).continuous.comp (.prodMk_right p)))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ der τ)
    ((continuous_finsetSum _ fun i _ ↦ cont i).intervalIntegrable 0 1),
    intervalIntegral.integral_finsetSum fun i _ ↦ (cont i).intervalIntegrable 0 1, Finset.mul_sum]
  simp only [average, intervalIntegral.integral_const_mul, mul_left_comm (χ p)]

/-- The derivative of a relation between the functions `D.eqs · i` with respect to one of them. -/
private theorem add_sum_partialDeriv_eq_zero [DecidableEq ι] {u : ι → X → ℝ}
    (hu : ∀ i, FlatFor D.slope (u i)) (rel : ∀ p, ∑ i, D.eqs p i * u i p = 0) {p : X}
    (hp : D.slope p ≠ 0) (j : ι) :
    u j p + ∑ i, D.eqs p i * D.partialDeriv j (u i) p = 0 := by
  let e : ι → ℝ := Pi.single j 1
  have eqs : HasDerivAt (fun s : ℝ ↦ D.eqs (p + D.dir ((s - 0) • e))) (D.slope p • e) 0 := by
    simp_rw [D.eqs_add]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_smul (D.slope p)).const_add (D.eqs p)
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp eqs i).mul (hasDerivAt_line (hu i) p e 0 0)).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun s ↦ rel _))
  rw [← mul_right_inj' hp, mul_zero, ← this]
  simp [partialDeriv, e, Pi.single_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_left_comm, hp]

/-- A function that is divisible by all powers of the slope and vanishes on the graph is a
combination of the functions `D.eqs · i`. -/
private theorem exists_eq_sum_eqs_mul [FiniteDimensional ℝ X] (h : FlatFor D.slope w)
    (graph : ∀ p, w (D.move (p, 0)) = 0) :
    ∃ v : ι → X → ℝ, (∀ i, FlatFor D.slope (v i)) ∧ ∀ p, w p = ∑ i, D.eqs p i * v i p := by
  classical
  obtain ⟨χ, sχ, cχ, one⟩ := exists_common_cutoff (w := fun _ : Unit ↦ w) fun _ ↦ h.support
  refine ⟨_, fun i ↦ flatFor_average sχ cχ (contDiff_const (c := 1)) (flatFor_partialDeriv h i),
    fun p ↦ ?_⟩
  rw [sum_eqs_mul_average continuous_const (flatFor_partialDeriv h) fun τ ↦
    (hasDerivAt_move h p τ).congr_deriv (by simp)]
  simpa [graph, move_one] using (one () p).symm

/-- A relation between the functions `D.eqs · i` is a combination of the Koszul relations. -/
private theorem exists_antisymmetric [FiniteDimensional ℝ X] {u : ι → X → ℝ}
    (hu : ∀ i, FlatFor D.slope (u i)) (rel : ∀ p, ∑ i, D.eqs p i * u i p = 0) :
    ∃ W : ι → ι → X → ℝ, (∀ i j, FlatFor D.slope (W i j)) ∧ (∀ i j p, W i j p = -W j i p) ∧
      ∀ j p, u j p = ∑ i, D.eqs p i * W i j p := by
  classical
  obtain ⟨χ, sχ, cχ, one⟩ := exists_common_cutoff fun i ↦ (hu i).support
  let curl (i j : ι) (p : X) : ℝ := D.partialDeriv i (u j) p - D.partialDeriv j (u i) p
  have hcurl (i j) : FlatFor D.slope (curl i j) := by
    simpa [curl, sub_eq_add_neg] using
      (flatFor_partialDeriv (hu j) i).add ((flatFor_partialDeriv (hu i) j).clm_comp (-1))
  have hW (i j) := flatFor_average sχ cχ contDiff_id (hcurl i j)
  refine ⟨_, hW, fun i j p ↦ ?_, fun j p ↦ ?_⟩
  · simp [average, curl, ← mul_neg, ← intervalIntegral.integral_neg]
  by_cases hp : D.slope p = 0
  · simp [(hu j).zero p hp, fun i ↦ (hW i j).zero p hp]
  -- by the relation, `τ * u j` has the derivative `∑ i, D.eqs p i * (τ * curl i j)` on the line
  rw [sum_eqs_mul_average continuous_id (hcurl · j) fun τ ↦
    ((hasDerivAt_id τ).mul (hasDerivAt_move (hu j) p τ)).congr_deriv ?_]
  · simpa [move_one] using (one j p).symm
  · have := add_sum_partialDeriv_eq_zero hu rel (p := D.move (p, τ)) (by rwa [slope_move]) j
    simp only [D.eqs_move (p := (p, τ)) hp, Pi.smul_apply, smul_eq_mul, mul_assoc] at this
    simp only [curl, id, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_left_comm _ τ]
    linear_combination this

/-- **Relations between the equations of a graph.** A relation between the functions `D.eqs · i` and
`m`, with coefficients that are divisible by all powers of the slope, is a combination of the Koszul
relations with coefficients of the same kind. -/
theorem exists_koszul [FiniteDimensional ℝ X] {m : X → ℝ} (hm : ContDiff ℝ ∞ m)
    (m_add : ∀ p a, m (p + D.dir a) = m p) (dense : Dense {p | m p ≠ 0}) {u : ι → X → ℝ}
    {u₀ : X → ℝ} (hu : ∀ i, FlatFor D.slope (u i)) (hu₀ : FlatFor D.slope u₀)
    (rel : ∀ p, ∑ i, D.eqs p i * u i p + m p * u₀ p = 0) :
    ∃ (v : ι → X → ℝ) (W : ι → ι → X → ℝ), (∀ i, FlatFor D.slope (v i)) ∧
      (∀ i j, FlatFor D.slope (W i j)) ∧ (∀ i j p, W i j p = -W j i p) ∧
        (∀ p, u₀ p = ∑ i, D.eqs p i * v i p) ∧
          ∀ j p, u j p = ∑ i, D.eqs p i * W i j p - m p * v j p := by
  -- on the graph the relation is `m * u₀ = 0`
  have graph (p : X) : u₀ (D.move (p, 0)) = 0 := by
    have cont := (contDiff_comp_move hu₀).continuous.comp (.prodMk_left (0 : ℝ))
    refine congrFun (cont.ext_on dense continuous_const fun p hp ↦ ?_) p
    by_cases h : D.slope p = 0
    · exact hu₀.zero _ ((D.slope_move _).trans h)
    · have : m (D.move (p, 0)) ≠ 0 := by rwa [move_eq, m_add]
      simpa [D.eqs_move (p := (p, 0)) h, this] using rel (D.move (p, 0))
  obtain ⟨v, hv, eq₀⟩ := exists_eq_sum_eqs_mul hu₀ graph
  obtain ⟨W, hW, anti, eq⟩ := exists_antisymmetric (u := fun j p ↦ u j p + m p • v j p)
    (fun j ↦ (hu j).add ((hv j).smul hm)) fun p ↦ by
      simpa [mul_add, Finset.sum_add_distrib, eq₀, Finset.mul_sum, mul_left_comm] using rel p
  exact ⟨v, W, hv, hW, anti, eq₀, fun j p ↦ eq_sub_of_add_eq (eq j p)⟩

end AffineEquations

end Resolution
