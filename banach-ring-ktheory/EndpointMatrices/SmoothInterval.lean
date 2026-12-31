module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Extendible smooth functions on a compact interval

The ring `smoothExt a b` consists of the functions on `[a, b]` which are restrictions of smooth
functions on open neighbourhoods of `[a, b]`. Every element is the restriction of a smooth function
on the whole line (`exists_contDiff_eqOn`), an element without zeros is a unit
(`isUnit_iff_forall_ne_zero`), and a square matrix over this ring is invertible exactly when all its
values are invertible matrices (`isUnit_matrix_iff`).
-/

@[expose] public section

open Set
open scoped ContDiff

namespace EndpointMatrices

variable {a b : ℝ}

/-- The ring `C^∞_ext([a, b]; ℂ)`: the functions on `[a, b]` which are restrictions of smooth
functions on open neighbourhoods of `[a, b]`. -/
def smoothExt (a b : ℝ) : Subalgebra ℂ (Icc a b → ℂ) where
  carrier := {f | ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧
    ∃ g : ℝ → ℂ, ContDiffOn ℝ ∞ g U ∧ ∀ x : Icc a b, g x = f x}
  mul_mem' := by
    rintro f₁ f₂ ⟨U₁, hU₁, hab₁, g₁, hg₁, h₁⟩ ⟨U₂, hU₂, hab₂, g₂, hg₂, h₂⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hab₁ hab₂, g₁ * g₂,
      (hg₁.mono inter_subset_left).mul (hg₂.mono inter_subset_right), fun x ↦ by simp [h₁, h₂]⟩
  add_mem' := by
    rintro f₁ f₂ ⟨U₁, hU₁, hab₁, g₁, hg₁, h₁⟩ ⟨U₂, hU₂, hab₂, g₂, hg₂, h₂⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hab₁ hab₂, g₁ + g₂,
      (hg₁.mono inter_subset_left).add (hg₂.mono inter_subset_right), fun x ↦ by simp [h₁, h₂]⟩
  algebraMap_mem' r :=
    ⟨univ, isOpen_univ, subset_univ _, fun _ ↦ r, contDiffOn_const, fun _ ↦ rfl⟩

namespace smoothExt

/-- The value of a function at a point of the interval, as a ring homomorphism. -/
def eval (x : Icc a b) : smoothExt a b →+* ℂ :=
  (Pi.evalRingHom (fun _ : Icc a b ↦ ℂ) x).comp (smoothExt a b).subtype

@[simp]
theorem eval_apply (x : Icc a b) (f : smoothExt a b) : eval x f = f.1 x := rfl

theorem ext_eval {f g : smoothExt a b} (h : ∀ x, eval x f = eval x g) : f = g :=
  Subtype.ext (funext h)

/-- The restriction to `[a, b]` of a smooth function on the line. -/
def ofContDiff (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : smoothExt a b :=
  ⟨fun x ↦ g x, univ, isOpen_univ, subset_univ _, g, hg.contDiffOn, fun _ ↦ rfl⟩

@[simp]
theorem coe_ofContDiff (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (x : Icc a b) :
    (ofContDiff g hg).1 x = g x := rfl

/-- Every element of `C^∞_ext([a, b]; ℂ)` is the restriction of a smooth function on the line. -/
theorem exists_contDiff_eqOn (f : smoothExt a b) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ x : Icc a b, g x = f.1 x := by
  obtain ⟨f, U, hU, hab, g, hg, hgf⟩ := f
  obtain ⟨L, hL, habL, hLU⟩ := exists_compact_between isCompact_Icc hU hab
  -- a cutoff which is `1` on `[a, b]` and `0` outside the interior of `L`
  obtain ⟨ψ, hψ, -, hψ₀, hψ₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_interior.isClosed_compl isClosed_Icc (disjoint_compl_left_iff_subset.2 habL)
  refine ⟨fun x ↦ ψ x • g x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ U
    · exact hψ.contDiffAt.smul ((hg x hx).contDiffAt (hU.mem_nhds hx))
    · have : (fun x ↦ ψ x • g x) =ᶠ[nhds x] fun _ ↦ 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hLU h)] with y hy
        rw [(hψ₀ y).1 fun h ↦ hy (interior_subset h), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · simpa only [(hψ₁ x).1 x.2, one_smul] using hgf x

theorem continuous_coe (f : smoothExt a b) : Continuous f.1 := by
  obtain ⟨g, hg, h⟩ := exists_contDiff_eqOn f
  have : f.1 = fun x : Icc a b ↦ g x := funext fun x ↦ (h x).symm
  rw [this]
  exact hg.continuous.comp continuous_subtypeVal

/-- A function which extends `f` agrees on `[a, b]` with `IccExtend h f`. -/
theorem eqOn_IccExtend (h : a ≤ b) {f : smoothExt a b} {g : ℝ → ℂ}
    (hgf : ∀ x : Icc a b, g x = f.1 x) : EqOn (IccExtend h f.1) g (Icc a b) :=
  fun x hx ↦ (IccExtend_of_mem h f.1 hx).trans (hgf ⟨x, hx⟩).symm

/-- An element of `C^∞_ext([a, b]; ℂ)` is a unit exactly when it has no zero. -/
theorem isUnit_iff_forall_ne_zero {f : smoothExt a b} : IsUnit f ↔ ∀ x, f.1 x ≠ 0 := by
  refine ⟨fun hf x ↦ (hf.map (eval x)).ne_zero, fun hf ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn f
  have hinv : (fun x ↦ (f.1 x)⁻¹) ∈ smoothExt a b := by
    refine ⟨{x | g x ≠ 0}, isOpen_ne_fun hg.continuous continuous_const, fun x hx ↦ ?_,
      fun x ↦ (g x)⁻¹, hg.contDiffOn.inv fun x hx ↦ hx, fun x ↦ congrArg _ (hgf x)⟩
    exact (hgf ⟨x, hx⟩).trans_ne (hf ⟨x, hx⟩)
  exact .of_mul_eq_one ⟨_, hinv⟩ (ext_eval fun x ↦ mul_inv_cancel₀ (hf x))

/-- A square matrix over `C^∞_ext([a, b]; ℂ)` is invertible exactly when its values are. -/
theorem isUnit_matrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (smoothExt a b)} : IsUnit M ↔ ∀ x, (M.map (eval x)).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_forall_ne_zero]
  refine forall_congr' fun x ↦ ?_
  rw [← eval_apply, RingHom.map_det]
  rfl

end smoothExt

end EndpointMatrices
