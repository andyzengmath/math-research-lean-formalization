module

public import GlobalResolutions.AffinePotential
public import GlobalResolutions.BarDifferential

@[expose] public section

/-!
# Joint smoothness and the base orbit of a flat potential

All statements use the original closed simplex. The derivative acts
only on the simplex variables, with the parameter fixed.
-/

open Set
open scoped ContDiff
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set V} {P : Set E}

/-- Prescribing a smooth affine initial value preserves joint smoothness
through the faces. This statement about the formula does not need flatness. -/
theorem potential_extends {a b : E × V → V →L[ℝ] ℝ} {o : V} {g₀ : E → PosAff}
    (cv : Convex ℝ S) (ho : o ∈ S)
    (ha : Extends (P ×ˢ S) a) (hb : Extends (P ×ˢ S) b)
    (hi : Extends P (fun t => (g₀ t).a)) (hj : Extends P (fun t => (g₀ t).b)) :
    let g := fun z : E × V =>
      potential o (fun x => a (z.1, x)) (fun x => b (z.1, x)) (g₀ z.1) z.2
    Extends (P ×ˢ S) (fun z => (g z).a) ∧ Extends (P ×ˢ S) (fun z => (g z).b) := by
  have hp := radial_extends cv ha ho
  have hw := extends_scale (extends_exp (extends_neg hp)) hb
  have hq := radial_extends cv hw ho
  exact ⟨(extends_exp hp).mul (extends_parameter hi),
    (extends_exp hp).mul (hq.add (extends_parameter hj))⟩

/-- The normalized potential carries the initial base point to the full
base map. The proof is valid on the locus where the anchor vanishes. -/
theorem BaseEquation.orbit {x y : V → ℝ} {a b : OneForm V} {o : V} {g : V → PosAff}
    (base : BaseEquation S x y a b) (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S)
    (ha : Extends S a) (h : Flat S a b) (ho : o ∈ S)
    (hg : IsPotential S a b g) (h₀ : g o = 1) :
    ∀ z ∈ S, (x z, y z) = g z • (x o, y o) := by
  have hy (z : V) (hz : z ∈ S) : y z = y o :=
    cv.is_const_of_fderivWithin_eq_zero (fun t ht => (base.second t ht).differentiableWithinAt)
      (fun t ht => (base.second t ht).fderivWithin (un t ht)) hz ho
  let f := fun z => (g z).a * x o + (g z).b * y o
  let c : OneForm V := fun z => y o • b z
  have hf (z : V) (hz : z ∈ S) : HasFDerivWithinAt f (f z • a z + c z) S z := by
    have e := ((hg.scale z hz).mul_const (x o)).add ((hg.shift z hz).mul_const (y o))
    have coeff : x o • ((g z).a • a z) + y o • ((g z).b • a z + b z) =
        f z • a z + c z := by
      ext v
      change x o * ((g z).a * a z v) + y o * ((g z).b * a z v + b z v) =
        ((g z).a * x o + (g z).b * y o) * a z v + y o * b z v
      ring
    rw [coeff] at e
    exact e
  have hp : ∀ z ∈ S, HasFDerivWithinAt (radial o a) (a z) S z :=
    fun _ hz => radial_derivative_within cv un ha ho h.first hz
  have hx (z : V) (hz : z ∈ S) : HasFDerivWithinAt x (x z • a z + c z) S z := by
    have e := base.first z hz
    rw [hy z hz] at e
    exact e
  have same := affine_solution_unique cv un hp hx hf ho (by simp [f, h₀])
  exact fun z hz => Prod.ext (same hz) (hy z hz)

/-- Local ambient smoothness of arbitrary coefficient fields. -/
def SmoothAlong {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set V) (f : V → F) : Prop :=
  ∀ x ∈ S, ∃ (U : Set V) (g : V → F), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ EqOn f g (S ∩ U)

variable [FiniteDimensional ℝ E]

/-- The potential in any simplex dimension with smooth parameters.
Uniqueness is equality on the closed simplex, independent of how the
coefficients and solutions are represented off it. -/
theorem simplex_potential {n : ℕ} {o : Times n} (ho : o ∈ ordered n)
    {a b : E × Times n → Times n →L[ℝ] ℝ} {g₀ : E → PosAff}
    (ha : SmoothAlong (P ×ˢ ordered n) a) (hb : SmoothAlong (P ×ˢ ordered n) b)
    (hi : SmoothAlong P (fun t => (g₀ t).a)) (hj : SmoothAlong P (fun t => (g₀ t).b))
    (h : ∀ t ∈ P, Flat (ordered n) (fun x => a (t, x)) (fun x => b (t, x))) :
    ∃ g : E × Times n → PosAff,
      Extends (P ×ˢ ordered n) (fun z => (g z).a) ∧
      Extends (P ×ˢ ordered n) (fun z => (g z).b) ∧
      ∀ t ∈ P, IsPotential (ordered n) (fun x => a (t, x)) (fun x => b (t, x))
        (fun x => g (t, x)) ∧ g (t, o) = g₀ t ∧
        ∀ f, IsPotential (ordered n) (fun x => a (t, x)) (fun x => b (t, x)) f →
          f o = g₀ t → EqOn f (fun x => g (t, x)) (ordered n) := by
  have ea : Extends (P ×ˢ ordered n) a := glue_extensions ha
  have eb : Extends (P ×ˢ ordered n) b := glue_extensions hb
  have smooth := potential_extends (g₀ := g₀) (convex_ordered n) ho ea eb
    (glue_extensions hi) (glue_extensions hj)
  refine ⟨fun z => potential o (fun x => a (z.1, x)) (fun x => b (z.1, x)) (g₀ z.1) z.2,
    smooth.1, smooth.2, ?_⟩
  exact fun t ht => flat_potential (convex_ordered n) (uniqueDiffOn_ordered n)
    (extends_slice ea ht) (extends_slice eb ht) (h t ht) ho (g₀ t)

end GlobalResolutions.Affine
