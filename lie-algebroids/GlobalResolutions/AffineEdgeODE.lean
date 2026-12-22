module

public import GlobalResolutions.AffineEdgeMatrix

@[expose] public section

/-!
# The original left equation on an edge

The two integrals use the original coefficients alone. Existence,
uniqueness and smooth dependence hold on the closed interval. The
construction applies before choosing a center or correcting the form.
-/

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem radial_line (a : OneForm ℝ) (t : ℝ) :
    radial 0 a t = ∫ s in (0 : ℝ)..t, a s 1 := by
  have h (s : ℝ) : a (s * t) t = t • a (s * t) 1 := by
    simpa using (a (s * t)).map_smul t (1 : ℝ)
  unfold radial
  simp only [sub_zero, zero_add, smul_eq_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right (fun s => a s 1), zero_mul, one_mul]

/-- Integral of a one-form up to time t on the oriented segment p to q. -/
def edgeIntegral (p q : V) (u : OneForm V) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, u (edgePoint p q s) (q - p)

@[simp] theorem edgeIntegral_zero (p q : V) (u : OneForm V) : edgeIntegral p q u 0 = 0 := by
  simp [edgeIntegral]

theorem edgeIntegral_eq_radial (p q : V) (u : OneForm V) :
    edgeIntegral p q u = radial 0 (edgeForm p q u) := by
  funext t
  simp only [radial_line, edgeForm_one, edgeIntegral]

def edgeSolution (p q : V) (a b : OneForm V) : ℝ → PosAff :=
  potential 0 (edgeForm p q a) (edgeForm p q b) 1

def edgeHolonomy (p q : V) (a b : OneForm V) : PosAff := edgeSolution p q a b 1

@[simp] theorem edgeSolution_zero (p q : V) (a b : OneForm V) :
    edgeSolution p q a b 0 = 1 :=
  potential_initial _ _ _ _

/-- r = exp(∫a) and s = r ∫(b/r). The positive scale belongs to the
group throughout the segment. -/
theorem edgeSolution_entries (p q : V) (a b : OneForm V) (t : ℝ) :
    let r := fun s => Real.exp (edgeIntegral p q a s)
    (edgeSolution p q a b t).a = r t ∧
      (edgeSolution p q a b t).b =
        r t * ∫ s in (0 : ℝ)..t, (r s)⁻¹ * b (edgePoint p q s) (q - p) := by
  simp only [edgeSolution, potential, PosAff.one_a, PosAff.one_b, mul_one, add_zero,
    edgeIntegral_eq_radial]
  refine ⟨trivial, congrArg (Real.exp (radial 0 (edgeForm p q a) t) * ·) ?_⟩
  rw [radial_line (weighted _ _)]
  simp [weighted, Real.exp_neg]

@[simp] theorem edgeHolonomy_refl (p : V) (a b : OneForm V) :
    edgeHolonomy p p a b = 1 := by
  obtain ⟨ha, hb⟩ := edgeSolution_entries p p a b 1
  exact PosAff.ext (by simpa [edgeIntegral, edgeHolonomy] using ha)
    (by simpa [edgeHolonomy] using hb)

variable {S : Set V} {p q : V} {a b u : OneForm V}

theorem edgeIntegral_deriv (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hu : Extends S u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (edgeIntegral p q u) (u (edgePoint p q t) (q - p)) (Icc 0 1) t := by
  rw [edgeIntegral_eq_radial, ← edgeForm_one]
  exact (radial_derivative_within (convex_Icc 0 1) uniqueDiffOn_Icc_zero_one
    (edgeForm_extends cv hp hq hu) (left_mem_Icc.mpr zero_le_one)
    (flat_line _ _ 0).first ht).hasDerivWithinAt

/-- The defining equation P′(t) = A(γ′(t)) P(t), also at t = 0 and t = 1. -/
theorem edgeSolution_deriv (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (ha : Extends S a) (hb : Extends S b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => (edgeSolution p q a b s).matrix)
      (formMatrix a b (edgePoint p q t) (q - p) * (edgeSolution p q a b t).matrix)
      (Icc 0 1) t := by
  have hg : HasLogDerivative (Icc 0 1) (edgeForm p q a) (edgeForm p q b)
      (edgeSolution p q a b) :=
    isPotential_iff_log_derivative.mp ((flat_line _ _ _).potential (convex_Icc 0 1)
      uniqueDiffOn_Icc_zero_one (edgeForm_extends cv hp hq ha) (edgeForm_extends cv hp hq hb)
      (left_mem_Icc.mpr zero_le_one) 1)
  have hd := hg.along (mapsTo_id _) ht (hasDerivAt_id' t).hasDerivWithinAt
  simpa only [id_eq, formMatrix, edgeForm_one] using hd

theorem edgeSolution_unique (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (ha : Extends S a) (hb : Extends S b) {P : ℝ → Mat₂} (hi : P 0 = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
      (formMatrix a b (edgePoint p q t) (q - p) * P t) (Icc 0 1) t) :
    EqOn P (fun t => (edgeSolution p q a b t).matrix) (Icc 0 1) :=
  matrix_solution_unique (A := fun t => formMatrix a b (edgePoint p q t) (q - p))
    (edgeSolution_deriv cv hp hq ha hb) hd (by rw [hi, edgeSolution_zero, PosAff.matrix_one])

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {α δ : M × V → V →L[ℝ] ℝ}

/-- Joint smoothness, with local extensions through both endpoints. -/
theorem edgeSolution_smooth (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (ha : SmoothFamily E S α) (hb : SmoothFamily E S δ) :
    let P := fun z : M × ℝ => edgeSolution p q (α.curry z.1) (δ.curry z.1) z.2
    SmoothFamily E (Icc 0 1) (fun z => (P z).a) ∧
      SmoothFamily E (Icc 0 1) (fun z => (P z).b) := by
  have h := familyPotential_smooth (g₀ := fun _ : M => (1 : PosAff))
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one)
    (edgeForm_smooth cv hp hq ha) (edgeForm_smooth cv hp hq hb) contMDiff_const contMDiff_const
  exact h

theorem edgeHolonomy_smooth (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (ha : SmoothFamily E S α) (hb : SmoothFamily E S δ) :
    let G := fun r => edgeHolonomy p q (α.curry r) (δ.curry r)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (G r).a) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (G r).b) := by
  obtain ⟨h₁, h₂⟩ := edgeSolution_smooth cv hp hq ha hb
  exact ⟨h₁.eval (right_mem_Icc.mpr zero_le_one), h₂.eval (right_mem_Icc.mpr zero_le_one)⟩

end GlobalResolutions.Affine
