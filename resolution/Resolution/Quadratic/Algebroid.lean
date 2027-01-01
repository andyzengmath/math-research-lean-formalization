module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Strict dg Lie algebroids

A Lie algebroid is described algebraically by its module of sections, a Lie–Rinehart algebra. This
file defines the differential graded version: a complex of modules over the ring of functions with a
graded Lie bracket, and an anchor to the derivations of the ring. Such a dg Lie algebroid is
determined by the values of its operations on elements that generate the module. It suffices that
they generate it locally, that is, after the multiplication by suitable functions.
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

namespace StrictDGLieAlgebroid

variable {𝕜 R L : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] [AddCommGroup L] [Module R L]

/-- An additive property of the elements of a strict dg Lie algebroid holds if it holds for the
elements of the parts. -/
theorem induction_part (A : StrictDGLieAlgebroid 𝕜 R L) {P : L → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (part : ∀ i, ∀ a ∈ A.part i, P a) (a : L) : P a :=
  Submodule.iSup_induction A.part (motive := P)
    (A.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top) part zero add

/-- The anchor of an element is the anchor of an element of degree zero. -/
theorem exists_part_zero (A : StrictDGLieAlgebroid 𝕜 R L) (a : L) :
    ∃ b ∈ A.part 0, A.anchor b = A.anchor a := by
  induction a using A.induction_part with
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add a b ha hb =>
    obtain ⟨a', mem, ha⟩ := ha
    obtain ⟨b', mem', hb⟩ := hb
    exact ⟨a' + b', add_mem mem mem', by rw [map_add, map_add, ha, hb]⟩
  | part i a ha =>
    cases i with
    | zero => exact ⟨a, ha, rfl⟩
    | succ i => exact ⟨0, zero_mem _, by rw [map_zero, A.anchor_zero ha]⟩

/-- Let `G i` be sets of elements of degree `-i`, and let `Θ i` be sets of functions such that two
elements of the module are equal if their products with all functions in `Θ i` are equal. Let `Θ 0`
have this property for functions too. If the products of the elements of degree `-i` with the
functions in `Θ i` are combinations of elements of `G i`, then a strict dg Lie algebroid is
determined by the differentials, the anchors and the brackets of the elements of the sets `G i`. -/
theorem ext_of_generators {A A' : StrictDGLieAlgebroid 𝕜 R L} (part : A.part = A'.part)
    {G : ℕ → Set L} (mem : ∀ i, G i ⊆ A.part i) {Θ : ℕ → Set R}
    (sepL : ∀ i, ∀ a b : L, (∀ θ ∈ Θ i, θ • a = θ • b) → a = b)
    (sepR : ∀ r s : R, (∀ θ ∈ Θ 0, θ * r = θ * s) → r = s)
    (gen : ∀ i, ∀ a ∈ A.part i, ∀ θ ∈ Θ i, θ • a ∈ Submodule.span R (G i))
    (d : ∀ i, ∀ a ∈ G (i + 1), A.d a = A'.d a) (anchor : ∀ a ∈ G 0, A.anchor a = A'.anchor a)
    (bracket : ∀ i j, ∀ a ∈ G i, ∀ b ∈ G j, A.bracket a b = A'.bracket a b) : A = A' := by
  have hd : A.d = A'.d := LinearMap.ext fun a ↦ by
    induction a using A.induction_part with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | part i a ha =>
      cases i with
      | zero => rw [A.d_zero ha, A'.d_zero (part ▸ ha)]
      | succ i =>
        refine sepL (i + 1) _ _ fun θ hθ ↦ ?_
        rw [← map_smul, ← map_smul]
        exact LinearMap.eqOn_span (d i) (gen (i + 1) a ha θ hθ)
  have ha : A.anchor = A'.anchor := LinearMap.ext fun a ↦ by
    induction a using A.induction_part with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | part i a ha =>
      cases i with
      | succ i => rw [A.anchor_zero ha, A'.anchor_zero (part ▸ ha)]
      | zero =>
        refine Derivation.ext fun r ↦ sepR _ _ fun θ hθ ↦ ?_
        have := LinearMap.eqOn_span anchor (gen 0 a ha θ hθ)
        rw [map_smul, map_smul] at this
        exact DFunLike.congr_fun this r
  -- if the brackets of `a` with the generators agree, then so do its brackets with all elements
  have extend {a : L} (h : ∀ j, ∀ b ∈ G j, A.bracket a b = A'.bracket a b) (b : L) :
      A.bracket a b = A'.bracket a b := by
    induction b using A.induction_part with
    | zero => rw [map_zero, map_zero]
    | add b c hb hc => rw [map_add, map_add, hb, hc]
    | part j b hb =>
      have span {b : L} (hb : b ∈ Submodule.span R (G j)) : A.bracket a b = A'.bracket a b := by
        induction hb using Submodule.span_induction with
        | mem b hb => exact h j b hb
        | zero => rw [map_zero, map_zero]
        | add b c _ _ hb hc => rw [map_add, map_add, hb, hc]
        | smul r b _ hb => rw [A.leibniz, A'.leibniz, hb, ha]
      refine sepL j _ _ fun θ hθ ↦ ?_
      have eq := span (gen j b hb θ hθ)
      rw [A.leibniz, A'.leibniz, ← ha] at eq
      exact add_right_cancel eq
  refine StrictDGLieAlgebroid.ext part hd ?_ ha
  ext1 a
  ext1 b
  refine extend (fun j b hb ↦ ?_) b
  induction a using A.induction_part with
  | zero => rw [map_zero, map_zero]
  | add a c ha hc =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ha, hc]
  | part i a hi =>
    rw [A.skew (mem j hb) hi, A'.skew (part ▸ mem j hb) (part ▸ hi),
      extend (fun i a hi ↦ bracket j i b hb a hi) a]

end StrictDGLieAlgebroid

end Resolution
