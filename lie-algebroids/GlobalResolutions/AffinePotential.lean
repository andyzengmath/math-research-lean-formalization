module

public import GlobalResolutions.AffineExtensions
public import GlobalResolutions.AffineFlatCorrection
public import GlobalResolutions.AffineGroup
public import GlobalResolutions.AffinePoincare

@[expose] public section

/-!
# Potentials of flat affine forms

The integrating factor exp(−p) reduces the translation equation to a
closed one-form. The same factor proves uniqueness for both entries.
The equations hold within a closed convex set in the base coordinates.
-/

open Set
open scoped ContDiff
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two scalar equations dg = A g, including the order of multiplication. -/
structure IsPotential (S : Set V) (a b : OneForm V) (g : V → PosAff) : Prop where
  scale : ∀ z ∈ S, HasFDerivWithinAt (fun t => (g t).a) ((g z).a • a z) S z
  shift : ∀ z ∈ S, HasFDerivWithinAt (fun t => (g t).b) ((g z).b • a z + b z) S z

def weighted (p : V → ℝ) (b : OneForm V) : OneForm V :=
  fun z => Real.exp (-p z) • b z

/-- The normalized potential multiplied on the right by the initial value. -/
def potential (o : V) (a b : OneForm V) (g₀ : PosAff) (z : V) : PosAff :=
  let p := radial o a
  let q := radial o (weighted p b)
  ⟨Real.exp (p z) * g₀.a, Real.exp (p z) * (q z + g₀.b), mul_pos (Real.exp_pos _) g₀.pos⟩

@[simp] theorem potential_initial (o : V) (a b : OneForm V) (g₀ : PosAff) :
    potential o a b g₀ o = g₀ := by
  ext <;> simp [potential]

theorem potential_right (o : V) (a b : OneForm V) (g₀ : PosAff) (z : V) :
    potential o a b g₀ z = potential o a b 1 z * g₀ := by
  ext <;> simp [potential, mul_add, add_comm]

variable {S : Set V} {a b : OneForm V} {o : V} {p : V → ℝ}

theorem Flat.closed_weighted (h : Flat S a b) (un : UniqueDiffOn ℝ S)
    (hb : DifferentiableOn ℝ b S) (hp : ∀ z ∈ S, HasFDerivWithinAt p (a z) S z)
    (z : V) (hz : z ∈ S) (v w : V) : curl S (weighted p b) z v w = 0 := by
  change curl S (fun t => Real.exp ((-p) t) • b t) z v w = 0
  rw [curl_scale (un z hz) (hp z hz).neg.exp (hb z hz), h.second z hz]
  change Real.exp (-p z) * (a z v * b z w - a z w * b z v) +
    Real.exp (-p z) * -a z v * b z w - Real.exp (-p z) * -a z w * b z v = 0
  ring

theorem Flat.potential (h : Flat S a b) (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S)
    (ha : Extends S a) (hb : Extends S b) (ho : o ∈ S) (g₀ : PosAff) :
    IsPotential S a b (potential o a b g₀) := by
  let p := radial o a
  let q := radial o (weighted p b)
  have hp : ∀ z ∈ S, HasFDerivWithinAt p (a z) S z :=
    fun _ hz => radial_derivative_within cv un ha ho h.first hz
  have hw : Extends S (weighted p b) :=
    extends_scale (extends_exp (extends_neg (extends_radial cv ha ho))) hb
  have hq : ∀ z ∈ S, HasFDerivWithinAt q (Real.exp (-p z) • b z) S z :=
    fun _ hz => radial_derivative_within cv un hw ho
      (h.closed_weighted un (extends_differentiable hb) hp) hz
  constructor
  · intro z hz
    have e := (hp z hz).exp.mul_const g₀.a
    rw [smul_smul, mul_comm g₀.a] at e
    exact e
  · intro z hz
    have e := (hp z hz).exp.mul ((hq z hz).add_const g₀.b)
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      smul_smul, mul_comm (q z + g₀.b), add_comm (b z)] at e
    exact e

private theorem factor_deriv {f : V → ℝ} {z : V}
    (hp : HasFDerivWithinAt p (a z) S z)
    (hf : HasFDerivWithinAt f (f z • a z + b z) S z) :
    HasFDerivWithinAt (fun t => Real.exp (-p t) * f t) (Real.exp (-p z) • b z) S z := by
  have e := hp.neg.exp.mul hf
  have eq : Real.exp (-p z) • (f z • a z + b z) + f z • (Real.exp (-p z) • -a z) =
      Real.exp (-p z) • b z := by
    ext v
    change Real.exp (-p z) * (f z * a z v + b z v) + f z * (Real.exp (-p z) * -a z v) =
      Real.exp (-p z) * b z v
    ring
  rw [Pi.neg_apply, eq] at e
  exact e

/-- A common inhomogeneous term is allowed in the uniqueness argument. -/
theorem affine_solution_unique {f g : V → ℝ} (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S)
    (hp : ∀ z ∈ S, HasFDerivWithinAt p (a z) S z)
    (hf : ∀ z ∈ S, HasFDerivWithinAt f (f z • a z + b z) S z)
    (hg : ∀ z ∈ S, HasFDerivWithinAt g (g z • a z + b z) S z)
    (ho : o ∈ S) (eq : f o = g o) : EqOn f g S := by
  have df := fun z hz => factor_deriv (a := a) (b := b) (hp z hz) (hf z hz)
  have dg := fun z hz => factor_deriv (a := a) (b := b) (hp z hz) (hg z hz)
  have he := cv.eqOn_of_fderivWithin_eq (fun z hz => (df z hz).differentiableWithinAt)
    (fun z hz => (dg z hz).differentiableWithinAt) un
    (fun z hz => ((df z hz).fderivWithin (un z hz)).trans
      ((dg z hz).fderivWithin (un z hz)).symm) ho (congrArg (Real.exp (-p o) * ·) eq)
  exact fun z hz => mul_left_cancel₀ (Real.exp_ne_zero _) (he hz)

theorem IsPotential.unique {f g : V → PosAff} (hf : IsPotential S a b f) (hg : IsPotential S a b g)
    (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S) (ha : Extends S a) (h : Flat S a b)
    (ho : o ∈ S) (eq : f o = g o) : EqOn f g S := by
  have hp : ∀ z ∈ S, HasFDerivWithinAt (radial o a) (a z) S z :=
    fun _ hz => radial_derivative_within cv un ha ho h.first hz
  have ea : EqOn (fun t => (f t).a) (fun t => (g t).a) S := by
    apply affine_solution_unique (b := 0) cv un hp _ _ ho (congrArg PosAff.a eq)
    · intro z hz
      simpa using hf.scale z hz
    · intro z hz
      simpa using hg.scale z hz
  have eb := affine_solution_unique cv un hp hf.shift hg.shift ho (congrArg PosAff.b eq)
  exact fun _ hz => PosAff.ext (ea hz) (eb hz)

/-- Existence and uniqueness are on the original domain. -/
theorem flat_potential (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S)
    (ha : Extends S a) (hb : Extends S b) (h : Flat S a b) (ho : o ∈ S) (g₀ : PosAff) :
    IsPotential S a b (potential o a b g₀) ∧ potential o a b g₀ o = g₀ ∧
      ∀ g, IsPotential S a b g → g o = g₀ → EqOn g (potential o a b g₀) S :=
  ⟨h.potential cv un ha hb ho _, potential_initial _ _ _ _, fun _ hg e =>
    hg.unique (h.potential cv un ha hb ho g₀) cv un ha h ho (e.trans (potential_initial _ _ _ _).symm)⟩

end GlobalResolutions.Affine
