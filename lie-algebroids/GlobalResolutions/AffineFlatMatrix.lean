module

public import GlobalResolutions.AffineFlatFamily

@[expose] public section

/-!
# Matrix equations for the affine potential

Relate the componentwise equations on a simplex to the matrix-valued
curvature and the right logarithmic derivative of the potential.
-/

open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Affine

/-- Embed a tangent row into the Lie algebra of the positive affine group. -/
def tangentRow : Plane →L[ℝ] Mat₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => !![c.1, c.2; 0, 0]
      map_add' := by
        intro p q
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_smul' := by
        intro s p
        ext i j
        fin_cases i <;> fin_cases j <;> simp }

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def formMatrix (a b : OneForm V) (z v : V) : Mat₂ := tangentRow (a z v, b z v)

def curvature (S : Set V) (a b : OneForm V) (z v w : V) : Mat₂ :=
  tangentRow (curl S a z v w, curl S b z v w) -
    (formMatrix a b z v * formMatrix a b z w - formMatrix a b z w * formMatrix a b z v)

theorem formMatrix_correction (a b u : OneForm V) (x y : V → ℝ) (z v : V) :
    formMatrix (a + y • u) (b - x • u) z v =
      formMatrix a b z v - u z v • Z (x z, y z) := by
  change !![a z v + y z * u z v, b z v - x z * u z v; 0, 0] =
    !![a z v, b z v; 0, 0] - u z v • !![-y z, x z; 0, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

theorem curvature_entries (S : Set V) (a b : OneForm V) (z v w : V) :
    curvature S a b z v w = !![curl S a z v w, curl S b z v w - wedge a b z v w; 0, 0] := by
  change !![curl S a z v w, curl S b z v w; 0, 0] -
    (!![a z v, b z v; 0, 0] * !![a z w, b z w; 0, 0] -
      !![a z w, b z w; 0, 0] * !![a z v, b z v; 0, 0]) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedge]
  ring

theorem flat_iff_zero_curvature (S : Set V) (a b : OneForm V) :
    Flat S a b ↔ ∀ z ∈ S, ∀ v w, curvature S a b z v w = 0 := by
  constructor
  · intro hf z hz v w
    rw [curvature_entries, hf.first z hz, hf.second z hz, sub_self]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    simp only [curvature_entries] at h
    refine ⟨fun z hz v w => ?_, fun z hz v w => ?_⟩
    · exact congrArg (fun M : Mat₂ => M 0 0) (h z hz v w)
    · exact sub_eq_zero.mp (congrArg (fun M : Mat₂ => M 0 1) (h z hz v w))

private theorem matrix_decomposition (g : PosAff) :
    g.matrix = tangentRow (g.a, g.b) + !![0, 0; 0, 1] := by
  change _ = !![g.a, g.b; 0, 0] + !![0, 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PosAff.matrix]

/-- The actual within-set derivative of the matrix function satisfies
dg g⁻¹ = A in every direction, also on each face. -/
theorem IsPotential.log_derivative {a b : OneForm V} {S : Set V} {g : V → PosAff}
    (h : IsPotential S a b g) {z : V} (hz : z ∈ S) :
    ∃ D : V →L[ℝ] Mat₂, HasFDerivWithinAt (fun t => (g t).matrix) D S z ∧
      ∀ v, D v * (g z)⁻¹.matrix = formMatrix a b z v := by
  have hp := (h.scale z hz).prodMk (h.shift z hz)
  have d := (tangentRow.hasFDerivAt.comp_hasFDerivWithinAt z hp).add_const
    (!![0, 0; 0, 1] : Mat₂)
  let D := tangentRow.comp (((g z).a • a z).prod ((g z).b • a z + b z))
  refine ⟨D, ?_, ?_⟩
  · simpa only [Function.comp_def, matrix_decomposition] using d
  · intro v
    have e : tangentRow ((g z).a * a z v, (g z).b * a z v + b z v) =
        formMatrix a b z v * (g z).matrix := by
      change !![(g z).a * a z v, (g z).b * a z v + b z v; 0, 0] =
        !![a z v, b z v; 0, 0] * (g z).matrix
      ext i j
      fin_cases i <;> fin_cases j <;> simp [PosAff.matrix] <;> ring
    change tangentRow ((g z).a * a z v, (g z).b * a z v + b z v) * (g z)⁻¹.matrix = _
    rw [e, mul_assoc, ← PosAff.matrix_mul, mul_inv_cancel, PosAff.matrix_one, mul_one]

/-- Right logarithmic derivative in the ambient matrix algebra. -/
def HasLogDerivative (S : Set V) (a b : OneForm V) (g : V → PosAff) : Prop :=
  ∀ z ∈ S, ∃ D : V →L[ℝ] Mat₂, HasFDerivWithinAt (fun t => (g t).matrix) D S z ∧
    ∀ v, D v * (g z)⁻¹.matrix = formMatrix a b z v

private def firstRow : Mat₂ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M 0 0, M 0 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Uniqueness for the scalar equations applies to every matrix solution. -/
theorem isPotential_iff_log_derivative {S : Set V} {a b : OneForm V} {g : V → PosAff} :
    IsPotential S a b g ↔ HasLogDerivative S a b g := by
  refine ⟨fun h _ hz => h.log_derivative hz, ?_⟩
  intro h
  have d (z : V) (hz : z ∈ S) :
      HasFDerivWithinAt (fun t => ((g t).a, (g t).b))
        (((g z).a • a z).prod ((g z).b • a z + b z)) S z := by
    obtain ⟨D, hd, he⟩ := h z hz
    have eq : firstRow.comp D = ((g z).a • a z).prod ((g z).b • a z + b z) := by
      apply ContinuousLinearMap.ext
      intro v
      have e : D v = formMatrix a b z v * (g z).matrix := by
        rw [← he v, mul_assoc, ← PosAff.matrix_mul, inv_mul_cancel, PosAff.matrix_one, mul_one]
      change (D v 0 0, D v 0 1) =
        ((g z).a * a z v, (g z).b * a z v + b z v)
      rw [e]
      change ((!![a z v, b z v; 0, 0] * (g z).matrix) 0 0,
        (!![a z v, b z v; 0, 0] * (g z).matrix) 0 1) = _
      simp [PosAff.matrix, mul_comm]
    rw [← eq]
    exact firstRow.hasFDerivAt.comp_hasFDerivWithinAt z hd
  exact ⟨fun z hz => (d z hz).fst, fun z hz => (d z hz).snd⟩

open GlobalResolutions.Kernel.Bar

/-- The rank-uniform correction and its potential, on any convex domain
of unique differentiation. The matrix statement uses the same initial
value for all competing solutions. -/
theorem rank_uniform_flat_correction {S : Set V} {o : V} {x y : V → ℝ} {a b u : OneForm V}
    (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S) (ho : o ∈ S)
    (hx : Extends S x) (hy : Extends S y)
    (ha : Extends S a) (hb : Extends S b) (hu : Extends S u)
    (base : BaseEquation S x y a b) (β : V → V → V → ℝ)
    (h₁ : ∀ z ∈ S, ∀ v w, curl S a z v w = -y z * β z v w)
    (h₂ : ∀ z ∈ S, ∀ v w, curl S b z v w = wedge a b z v w + x z * β z v w)
    (du : ∀ z ∈ S, ∀ v w, curl S u z v w = β z v w) (g₀ : PosAff) :
    let ξ := a + y • u
    let ζ := b - x • u
    let g := potential o ξ ζ g₀
    BaseEquation S x y ξ ζ ∧ (∀ z ∈ S, ∀ v w, curvature S ξ ζ z v w = 0) ∧
      HasLogDerivative S ξ ζ g ∧ g o = g₀ ∧
      (∀ f, HasLogDerivative S ξ ζ f → f o = g₀ → Set.EqOn f g S) ∧
      ∀ z ∈ S, (x z, y z) = g z • (g₀⁻¹ • (x o, y o)) := by
  obtain ⟨hc, hf⟩ := flat_correction un (extends_differentiable ha) (extends_differentiable hb)
    (extends_differentiable hu) base β h₁ h₂ du
  obtain ⟨eξ, eζ⟩ := corrected_extends hx hy ha hb hu
  obtain ⟨hg, hi, unique⟩ := flat_potential cv un eξ eζ hf ho g₀
  refine ⟨hc, (flat_iff_zero_curvature _ _ _).mp hf, isPotential_iff_log_derivative.mp hg, hi,
    fun f h => unique f (isPotential_iff_log_derivative.mpr h), ?_⟩
  intro z hz
  rw [potential_right, mul_smul, smul_inv_smul]
  exact hc.orbit cv un eξ hf ho (hf.potential cv un eξ eζ ho 1)
    (potential_initial _ _ _ _) z hz

end GlobalResolutions.Affine
