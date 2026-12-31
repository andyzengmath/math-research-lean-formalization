module

public import Resolution.Analysis.Local
public import Resolution.Quadratic.TwistedComparison
public import Resolution.Quadratic.TwistedExterior
public import Resolution.Quadratic.TwistedLeading

/-!
# The homology of a resolution on the zero section

The restriction to the zero section of a resolution of the twisted family is a complex of vector
spaces for every `θ`. The derivatives `leading P θ` and `secondary P (D 0) θ` identify its homology
with `ℝ³ = ⋀² ℝ³` in degree zero and with `ℝ = ⋀³ ℝ³` in degree one, and the higher homology
vanishes.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {a : smoothOn (⊤ : Opens ℝ)} {U : Opens (ℝ × Coord 3)} {rank : ℕ → ℕ}
  {g : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ} {P : Fin (rank 0) → ℝ × Coord 3 → ℝ × Coord 3}
  {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)}

/-- The derivative of `t u` at the point `t = 0` of a line in the normal space is the value of `u`.
-/
private theorem twistedZero_hasDerivAt_mul {u : ℝ × Coord 3 → ℝ} {θ : ℝ}
    (hu : SmoothNear u (θ, 0)) (η : Coord 3) :
    HasDerivAt (fun t : ℝ ↦ t * u (θ, t • η)) (u (θ, 0)) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_normalLine hu η)

/-- If a component of the normal part of a field is `t u` on the line in the direction of a
coordinate, then its derivative in this direction is the value of `u`. -/
private theorem twistedZero_normalDeriv {Y : ℝ × Coord 3 → ℝ × Coord 3} {u : ℝ × Coord 3 → ℝ}
    {θ : ℝ} (hY : SmoothNear Y (θ, 0)) (hu : SmoothNear u (θ, 0)) {i c : Fin 3}
    (h : ∀ᶠ t : ℝ in 𝓝 0, (Y (θ, t • Pi.single i 1)).2 c = t * u (θ, t • Pi.single i 1)) :
    normalDeriv Y i θ c = u (θ, 0) :=
  (hasDerivAt_normalDeriv hY i c).unique
    ((twistedZero_hasDerivAt_mul hu _).congr_of_eventuallyEq h)

/-- The combinations of the fields `X₂₃`, `X₃₁`, `X₁₂` on the lines with the directions `y₁` and
`y₂`. -/
private theorem twistedZero_sum_exteriorField (w : Fin 3 → ℝ) (θ t : ℝ) :
    (∑ i, w i • exteriorField (twistedForm a) i (θ, t • Pi.single 1 1)).2 2 = t * w 0 ∧
    (∑ i, w i • exteriorField (twistedForm a) i (θ, t • Pi.single 0 1)).2 2 = t * -w 1 ∧
    (∑ i, w i • exteriorField (twistedForm a) i (θ, t • Pi.single 0 1)).2 1 = t * w 2 := by
  simp [exteriorField, quadraticField, value_gradient_twistedForm, Fin.sum_univ_three, mul_comm]

/-- Let `P j = ∑ᵢ Wᵢⱼ Xᵢ` as germs at `(θ, 0)`, where the `Xᵢ` are the fields `X₂₃`, `X₃₁`, `X₁₂` of
the form `y₁² + y₂² + a(θ) y₃²`. Then `leading P θ` is the matrix of the values of the `Wᵢⱼ`. -/
theorem map_germEval_eq_leading {k : ℕ} {P : Fin k → ℝ × Coord 3 → ℝ × Coord 3} {θ : ℝ}
    (smooth : ∀ j, SmoothNear (P j) (θ, 0))
    {W : Matrix (Fin 3) (Fin k) (SmoothGerm ((θ, 0) : ℝ × Coord 3))}
    (hW : ∀ j, (P j : Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3)) =
      ∑ i, W i j • (exteriorField (twistedForm a) i :
        Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3))) :
    W.map (germEval ((θ, 0) : ℝ × Coord 3)) = leading P θ := by
  choose w hw ew using fun i j ↦ exists_germAt (W i j)
  ext i j
  have near : P j =ᶠ[𝓝 (θ, 0)] fun x ↦ ∑ i, w i j x • exteriorField (twistedForm a) i x := by
    refine Germ.coe_eq.mp ((hW j).trans ?_)
    simp only [← ew]
    exact sum_germAt_smul (fun i ↦ hw i j) _
  have line := eventually_normalLine near
  rw [Matrix.map_apply, ← ew, germEval_germAt]
  fin_cases i
  · refine (twistedZero_normalDeriv (smooth j) (hw 0 j) ?_).symm
    filter_upwards [line _] with t ht
    exact (congrArg (·.2 2) ht).trans (twistedZero_sum_exteriorField _ θ t).1
  · refine (neg_eq_iff_eq_neg.mpr (twistedZero_normalDeriv (smooth j) (hw 1 j).neg ?_)).symm
    filter_upwards [line _] with t ht
    exact (congrArg (·.2 2) ht).trans (twistedZero_sum_exteriorField _ θ t).2.1
  · refine (twistedZero_normalDeriv (smooth j) (hw 2 j) ?_).symm
    filter_upwards [line _] with t ht
    exact (congrArg (·.2 1) ht).trans (twistedZero_sum_exteriorField _ θ t).2.2

/-- In the situation of `map_germEval_eq_leading` let `W M = f Y`, where `f` is the covector of the
form. Then the values of `Y` and the matrix `secondary P M θ` agree on the kernel of `M (θ, 0)`. -/
theorem map_germEval_eq_secondary {k l : ℕ} {P : Fin k → ℝ × Coord 3 → ℝ × Coord 3} {θ : ℝ}
    (smooth : ∀ j, SmoothNear (P j) (θ, 0)) (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U)
    {M : Matrix (Fin k) (Fin l) (smoothOn U)}
    {W : Matrix (Fin 3) (Fin k) (SmoothGerm ((θ, 0) : ℝ × Coord 3))}
    {Y : Matrix (Fin 1) (Fin l) (SmoothGerm ((θ, 0) : ℝ × Coord 3))}
    (hW : ∀ j, (P j : Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3)) =
      ∑ i, W i j • (exteriorField (twistedForm a) i :
        Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3)))
    (hY : W * M.map (germOn (⟨(θ, 0), zero θ⟩ : U)) =
      gradientColumn (twistedForm a) ⟨θ, trivial⟩ 0 * Y)
    {v : Fin l → ℝ} (hv : alongZero zero M θ *ᵥ v = 0) :
    Y.map (germEval ((θ, 0) : ℝ × Coord 3)) *ᵥ v = secondary P M θ *ᵥ v := by
  choose w hw ew using fun j ↦ exists_germAt (W 0 j)
  choose y hy ey using fun b ↦ exists_germAt (Y 0 b)
  -- the first row of the equation `W M = f Y`, for functions
  have near (b : Fin l) : ∀ᶠ x in 𝓝 ((θ, 0) : ℝ × Coord 3),
      ∑ j, w j x * extend (M j b).1 x = x.2 0 * y b x := by
    have entry : ∑ j, W 0 j * germOn (⟨(θ, 0), zero θ⟩ : U) (M j b) =
        toGerm ⟨θ, trivial⟩ 0 (gradient (twistedForm a) 0) * Y 0 b :=
      (congrFun (congrFun hY 0) b).trans (Fin.sum_univ_one _)
    have germ := (map_sum (smoothGerms _).subtype _ _).symm.trans (congrArg Subtype.val entry)
    simp only [← ew, ← ey] at germ
    filter_upwards [Germ.coe_eq.mp ((sum_germAt_smul hw fun j ↦ extend (M j b).1).symm.trans
      germ)] with x hx
    exact hx.trans (congrArg (· * y b x) (value_gradient_twistedForm a x 0))
  have valueW (j : Fin k) : leading P θ 0 j = w j (θ, 0) := by
    rw [← map_germEval_eq_leading smooth hW, Matrix.map_apply, ← ew, germEval_germAt]
  have valueY (b : Fin l) : Y.map (germEval ((θ, 0) : ℝ × Coord 3)) 0 b = y b (θ, 0) := by
    rw [Matrix.map_apply, ← ey, germEval_germAt]
  have relation (j : Fin k) : ∑ b, extend (M j b).1 (θ, 0) * v b = 0 := by
    simp only [extend_of_mem _ (zero θ)]
    exact congrFun hv j
  have swap (u : Fin k → ℝ) (A : Fin k → Fin l → ℝ) :
      ∑ j, u j * ∑ b, A j b * v b = ∑ b, (∑ j, u j * A j b) * v b :=
    Matrix.dotProduct_mulVec u A v
  -- the derivative of the equation, applied to `v`, in the direction `y₁`
  have left := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_normalLine (hw j) (Pi.single 0 1)).fun_mul
      (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
        (hasDerivAt_normalLine (smoothNear_extend (M j b) ⟨_, zero θ⟩) (Pi.single 0 1)).mul_const
          (v b))
  have right := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
    (twistedZero_hasDerivAt_mul (hy b) (Pi.single 0 1)).mul_const (v b)
  have eq := left.unique <| right.congr_of_eventuallyEq <| by
    filter_upwards [eventually_normalLine (eventually_all.mpr near) (Pi.single 0 1)] with t ht
    simp [swap, ht]
  simp only [zero_smul, relation, mul_zero, zero_add, ← valueW, ← valueY, swap] at eq
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact eq.symm

/-- **The homology on the zero section.** The restriction to the point `(θ, 0)` of a resolution of
the twisted family has the homology `ℝ³` in degree zero, by the map `leading P θ`, and `ℝ` in degree
one, by the restriction of `secondary P (D 0) θ` to the kernel of the differential. The higher
homology vanishes. -/
theorem IsTwistedResolution.homology_zeroSection
    (h : IsTwistedResolution (quadraticModule (twistedForm a)) U g P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (θ : ℝ) :
    IsHomologyIso (fun i ↦ alongZero zero (D i) θ) (leading P θ) (secondary P (D 0) θ) := by
  have smooth (j) : SmoothNear (P j) (θ, 0) := h.smooth j _ (zero θ)
  have vanish : (gradientColumn (twistedForm a) ⟨θ, trivial⟩ 0).map (germEval _) = 0 := by
    ext i b
    refine (germEval_germAt (smoothNear_value (gradient (twistedForm a) i) _ _)).trans ?_
    rw [value_gradient_twistedForm]
    fin_cases i <;> simp
  have eval (i : ℕ) : ((D i).map (germOn (⟨(θ, 0), zero θ⟩ : U))).map (germEval _) =
      alongZero zero (D i) θ :=
    Matrix.ext fun _ _ ↦ extend_coe _ _
  obtain ⟨W, Y, hW, hY, sur, ex, onto, ker, high⟩ := exists_comparison
    (R := SmoothGerm ((θ, 0) : ℝ × Coord 3))
    (N := Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3))
    (P := fun j ↦ (P j : Germ (𝓝 ((θ, 0) : ℝ × Coord 3)) (ℝ × Coord 3)))
    (D := fun i ↦ (D i).map (germOn (⟨(θ, 0), zero θ⟩ : U)))
    (exteriorField_exact (corankLEOne_twistedForm a) ⟨θ, trivial⟩ 0)
    (gradientColumn_injective (corankLEOne_twistedForm a) ⟨θ, trivial⟩ 0)
    ((h.generates _ (zero θ)).trans (generated_exteriorField _ ⟨θ, trivial⟩ 0).symm)
    (h.exact_anchor _ (zero θ)) (fun i ↦ h.exact_map i _ (zero θ)) (germEval _) vanish
  simp only [eval, map_germEval_eq_leading smooth hW] at sur ex onto ker high
  have same {v} (hv : alongZero zero (D 0) θ *ᵥ v = 0) :=
    map_germEval_eq_secondary smooth zero hW hY hv
  refine ⟨sur, ex, fun w ↦ ?_, fun v ↦ (and_congr_right fun hv ↦ ?_).trans (ker v), high⟩
  · obtain ⟨v, hv, e⟩ := onto w
    exact ⟨v, hv, (same hv).symm.trans e⟩
  · rw [same hv]

end Resolution
