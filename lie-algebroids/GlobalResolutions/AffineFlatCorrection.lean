module

public import GlobalResolutions.AffineRadial
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing fake curvature in arbitrary rank

All derivatives are taken within the simplex, with the external parameter
fixed. The equations below need only the displayed primitive and the two
curvature components. No division by a base coordinate is involved.
-/

open Set
open scoped ContDiff
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def wedge (a b : OneForm V) (z v w : V) : ℝ :=
  a z v * b z w - a z w * b z v

/-- dσ = Aσ for the action on the affine plane. -/
structure BaseEquation (S : Set V) (x y : V → ℝ) (a b : OneForm V) : Prop where
  first : ∀ z ∈ S, HasFDerivWithinAt x (x z • a z + y z • b z) S z
  second : ∀ z ∈ S, HasFDerivWithinAt y (0 : V →L[ℝ] ℝ) S z

/-- The two entries of dA − A ∧ A = 0. -/
structure Flat (S : Set V) (a b : OneForm V) : Prop where
  first : ∀ z ∈ S, ∀ v w, curl S a z v w = 0
  second : ∀ z ∈ S, ∀ v w, curl S b z v w = wedge a b z v w

variable {S : Set V} {z : V} {a b u : OneForm V} {x y : V → ℝ}

theorem curl_scale {c : V → ℝ} {dc : V →L[ℝ] ℝ} (hz : UniqueDiffWithinAt ℝ S z)
    (hc : HasFDerivWithinAt c dc S z) (ha : DifferentiableWithinAt ℝ a S z) (v w : V) :
    curl S (fun t => c t • a t) z v w =
      c z * curl S a z v w + dc v * a z w - dc w * a z v := by
  have hd := (hc.smul ha.hasFDerivWithinAt).fderivWithin hz
  unfold curl
  change fderivWithin ℝ (c • a) S z v w - fderivWithin ℝ (c • a) S z w v = _
  rw [hd]
  change c z * fderivWithin ℝ a S z v w + dc v * a z w -
    (c z * fderivWithin ℝ a S z w v + dc w * a z v) = _
  ring

private theorem curl_add (hz : UniqueDiffWithinAt ℝ S z)
    (ha : DifferentiableWithinAt ℝ a S z) (hb : DifferentiableWithinAt ℝ b S z) (v w : V) :
    curl S (a + b) z v w = curl S a z v w + curl S b z v w := by
  unfold curl
  rw [(ha.hasFDerivWithinAt.add hb.hasFDerivWithinAt).fderivWithin hz]
  change fderivWithin ℝ a S z v w + fderivWithin ℝ b S z v w -
    (fderivWithin ℝ a S z w v + fderivWithin ℝ b S z w v) = _
  ring

private theorem curl_sub (hz : UniqueDiffWithinAt ℝ S z)
    (ha : DifferentiableWithinAt ℝ a S z) (hb : DifferentiableWithinAt ℝ b S z) (v w : V) :
    curl S (a - b) z v w = curl S a z v w - curl S b z v w := by
  unfold curl
  rw [(ha.hasFDerivWithinAt.sub hb.hasFDerivWithinAt).fderivWithin hz]
  change fderivWithin ℝ a S z v w - fderivWithin ℝ b S z v w -
    (fderivWithin ℝ a S z w v - fderivWithin ℝ b S z w v) = _
  ring

/-- Subtract Zσ u from the affine matrix form. A chosen primitive du = β
suffices for both the base and flatness assertions. -/
theorem flat_correction (un : UniqueDiffOn ℝ S)
    (ha : DifferentiableOn ℝ a S) (hb : DifferentiableOn ℝ b S) (hu : DifferentiableOn ℝ u S)
    (base : BaseEquation S x y a b) (β : V → V → V → ℝ)
    (h₁ : ∀ z ∈ S, ∀ v w, curl S a z v w = -y z * β z v w)
    (h₂ : ∀ z ∈ S, ∀ v w, curl S b z v w = wedge a b z v w + x z * β z v w)
    (du : ∀ z ∈ S, ∀ v w, curl S u z v w = β z v w) :
    BaseEquation S x y (a + y • u) (b - x • u) ∧ Flat S (a + y • u) (b - x • u) := by
  refine ⟨⟨?_, base.second⟩, ⟨?_, ?_⟩⟩
  · intro p hp
    have eq : x p • (a + y • u) p + y p • (b - x • u) p =
        x p • a p + y p • b p := by
      ext v
      change x p * (a p v + y p * u p v) + y p * (b p v - x p * u p v) =
        x p * a p v + y p * b p v
      ring
    rw [eq]
    exact base.first p hp
  · intro p hp v w
    have dy := base.second p hp
    rw [curl_add (un p hp) (ha p hp) (dy.differentiableWithinAt.smul (hu p hp)), h₁ p hp]
    change -y p * β p v w + curl S (fun t => y t • u t) p v w = 0
    rw [curl_scale (un p hp) dy (hu p hp), du p hp]
    change -y p * β p v w + (y p * β p v w + 0 * u p w - 0 * u p v) = 0
    ring
  · intro p hp v w
    have dx := base.first p hp
    rw [curl_sub (un p hp) (hb p hp) (dx.differentiableWithinAt.smul (hu p hp)), h₂ p hp]
    change _ - curl S (fun t => x t • u t) p v w = _
    rw [curl_scale (un p hp) dx (hu p hp), du p hp]
    change a p v * b p w - a p w * b p v + x p * β p v w -
        (x p * β p v w + (x p * a p v + y p * b p v) * u p w -
          (x p * a p w + y p * b p w) * u p v) =
      (a p v + y p * u p v) * (b p w - x p * u p w) -
        (a p w + y p * u p w) * (b p v - x p * u p v)
    ring

end GlobalResolutions.Affine
