module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Strict dg Lie algebroids

A Lie algebroid is described algebraically by its module of sections, a Lie–Rinehart algebra. This
file defines the differential graded version: a complex of modules over the ring of functions with a
graded Lie bracket, and an anchor to the derivations of the ring.
-/

@[expose] public section

noncomputable section

namespace Resolution

/-- A strict dg Lie algebroid over the commutative `𝕜`-algebra `R`, in degrees `0, -1, -2, …`: a
module `L` that is the direct sum of submodules `part i` of degree `-i`, with an `R`-linear
differential of degree one, a graded skew bracket of degree zero with the graded Jacobi identity,
and an anchor to the derivations of `R` that vanishes in the negative degrees. The Leibniz rule
connects bracket and anchor, the differential is a derivation of the bracket, and the anchor
is a morphism of Lie algebras that vanishes on boundaries. -/
@[ext]
structure StrictDGLieAlgebroid (𝕜 R L : Type) [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    [AddCommGroup L] [Module R L] where
  /-- The part of degree `-i`. -/
  part : ℕ → Submodule R L
  isInternal : DirectSum.IsInternal part
  /-- The differential. -/
  d : L →ₗ[R] L
  /-- The bracket. It is additive in each argument, and `𝕜`-bilinear by the Leibniz rule and the
  skew symmetry. -/
  bracket : L →+ L →+ L
  /-- The anchor. -/
  anchor : L →ₗ[R] Derivation 𝕜 R R
  d_mem : ∀ {i a}, a ∈ part (i + 1) → d a ∈ part i
  d_zero : ∀ {a}, a ∈ part 0 → d a = 0
  d_d : ∀ a, d (d a) = 0
  bracket_mem : ∀ {i j a b}, a ∈ part i → b ∈ part j → bracket a b ∈ part (i + j)
  anchor_zero : ∀ {i a}, a ∈ part (i + 1) → anchor a = 0
  skew : ∀ {i j a b}, a ∈ part i → b ∈ part j →
    bracket b a = -((-1 : R) ^ (i * j) • bracket a b)
  jacobi : ∀ {i j a b}, a ∈ part i → b ∈ part j → ∀ c,
    bracket a (bracket b c) =
      bracket (bracket a b) c + (-1 : R) ^ (i * j) • bracket b (bracket a c)
  leibniz : ∀ a (h : R) b, bracket a (h • b) = h • bracket a b + anchor a h • b
  d_bracket : ∀ {i a}, a ∈ part i → ∀ b,
    d (bracket a b) = bracket (d a) b + (-1 : R) ^ i • bracket a (d b)
  anchor_bracket : ∀ a b, anchor (bracket a b) = ⁅anchor a, anchor b⁆
  anchor_d : ∀ a, anchor (d a) = 0

/-- An additive property of the elements of a strict dg Lie algebroid holds if it holds for the
elements of the parts. -/
theorem StrictDGLieAlgebroid.induction_part {𝕜 R L : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    [AddCommGroup L] [Module R L] (A : StrictDGLieAlgebroid 𝕜 R L) {P : L → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (part : ∀ i, ∀ a ∈ A.part i, P a) (a : L) : P a :=
  Submodule.iSup_induction A.part (motive := P)
    (A.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top) part zero add

end Resolution
