module

public import Submersion.Interval.Rational.Quotient

/-!
# A finite matrix condition at a conjugate pair

A triple represents D₀ + xD₁ + (x²+b²)D₂. Its residue is D₀ + ibD₁.
The condition only involves matrices, the two residue coefficients
of each row and a tolerance bⁿ. The factors have degree at most two.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {p d m n : ℕ} {a z b B K : ℝ}

structure Triple (p : ℕ) where
  base : Mat p p
  slope : Mat p p
  rest : Mat p p

namespace Triple

def value (T : Triple p) (b x : ℝ) : Mat p p :=
  (x^2+b^2) • T.rest + (T.base + x • T.slope)

structure Bounded (T : Triple p) (K : ℝ) : Prop where
  base : ‖T.base‖ ≤ K
  slope : ‖T.slope‖ ≤ K
  rest : ‖T.rest‖ ≤ K

def cost (m : ℕ) (K : ℝ) := max K (2^m * quadCost m * K + Local.linearCost m K)

theorem expand {T : Triple p} (h : T.Bounded K)
    (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a) (m : ℕ) :
    Expansion a z b m (cost m K) (fun t ↦ T.value b (t-z)) T.base T.slope := by
  have l : K ≤ cost m K := le_max_left _ _
  have u := (quad_bound ha hz hb m).smul (constant_bound _ h.rest)
  exact ⟨(u.add (affine_bound ha hz m h.base h.slope)).weaken (le_max_right _ _),
    h.base.trans l, h.slope.trans l, _, (constant_bound m h.rest).weaken l, fun _ _ ↦ rfl⟩

end Triple

/-- The finite-dimensional input needed at a nonreal root. The error tolerance
is squared in the hypothesis and appears to the first power in the conclusions. -/
def MatrixChoice (d p : ℕ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (b : ℝ), 0 < b → b ≤ 1 → ∀ (n : ℕ) (P Q : Mat d p) (u v : Rows H p),
      ‖P‖ ≤ B → ‖Q‖ ≤ B → ‖u‖ ≤ B → ‖v‖ ≤ B →
      Small b (n*2) B (realPart b P Q u v) (imagPart P Q u v) →
      ∃ D E : Triple p, D.Bounded K ∧ E.Bounded K ∧
        (∀ x, mix (D.value b x) (E.value b x) = (x^2+b^2) • eye p) ∧
        Small b n K (realPart b P Q D.base D.slope) (imagPart P Q D.base D.slope) ∧
        Small b n K (realPart b E.base E.slope u v) (imagPart E.base E.slope u v)

def endo (A : Mat p p) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun := mix A
  map_add' := mix_add A
  map_smul' := mix_smul A

theorem pivot_of_product {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Y : Rows H p) {D E : Mat p p} {q : ℝ} (nz : q ≠ 0) (de : mix D E = q • eye p) :
    Pivot q Y D E := by
  have s : Function.Surjective (endo D) := by
    intro v
    refine ⟨q⁻¹ • mix E v, ?_⟩
    change mix D _ = _
    rw [mix_smul, ← mix_assoc, de, smul_mix, eye_mix, inv_smul_smul₀ nz]
  refine ⟨de, matrix_ext ?_, fun e ↦ (nz e).elim⟩
  intro v
  apply (LinearMap.injective_iff_surjective.mpr s)
  change mix D _ = mix D _
  rw [mix_assoc E, ← mix_assoc D E, de, smul_mix, smul_mix, eye_mix, eye_mix, mix_smul]

end Submersion.Interval.Local.Rational
