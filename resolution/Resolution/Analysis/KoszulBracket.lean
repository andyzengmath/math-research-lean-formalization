module

public import Resolution.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Tactic.LinearCombination

/-!
# The Koszul bracket of a Poisson bivector

A bivector `π` on an open set `U` of a normed space `X` is given by the linear maps `π♯` from the
covectors to the vectors with `β (π♯ α) = π (α, β)`. It is a Poisson bivector if the bracket
`{g, h} = π (dg, dh)` of smooth functions satisfies the Jacobi identity (`PoissonBivector`). The
Koszul bracket of two `1`-forms is

`[α, β] = L_{π♯ α} β - L_{π♯ β} α - d (π (α, β))`,

where `L` is the Lie derivative (`koszulBracket`). This file proves the identities of a Lie
algebroid for this bracket and the anchor `π♯`, at the points of `U` and for forms that are smooth
near the point:

* `[dg, dh] = d {g, h}` (`PoissonBivector.koszulBracket_fderiv`);
* `[α, f β] = f [α, β] + df (π♯ α) β` (`PoissonBivector.koszulBracket_smul`);
* `π♯ [α, β] = [π♯ α, π♯ β]` (`PoissonBivector.sharp_koszulBracket`);
* the Jacobi identity (`PoissonBivector.koszulBracket_jacobi`).

The space `X` can have infinite dimension.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace VectorField
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X} {x : X}

/-! ### Poisson bivectors -/

/-- The bracket `{g, h} = π (dg, dh)` of two functions for the bivector with the maps `π♯ = S`. It
is the derivative of `h` along the Hamiltonian field `π♯ dg` of `g`. -/
def bivectorBracket (S : X → (X →L[ℝ] ℝ) →L[ℝ] X) (g h : X → ℝ) (x : X) : ℝ :=
  fderiv ℝ h x (S x (fderiv ℝ g x))

/-- A **Poisson bivector** `π` on the open set `U`, given by the maps `π♯`. The values of `sharp` at
the points outside `U` have no meaning. -/
structure PoissonBivector (U : Opens X) where
  /-- The linear map `π♯` from the covectors to the vectors at a point, with the convention
  `β (π♯ α) = π (α, β)`. -/
  sharp : X → (X →L[ℝ] ℝ) →L[ℝ] X
  /-- The bivector is smooth on `U`. -/
  contDiffOn_sharp : ContDiffOn ℝ ∞ sharp U
  /-- The bivector is alternating. -/
  apply_self : ∀ x ∈ U, ∀ α : X →L[ℝ] ℝ, α (sharp x α) = 0
  /-- The bracket `{g, h} = π (dg, dh)` satisfies the Jacobi identity. -/
  jacobi : ∀ x ∈ U, ∀ f g h : X → ℝ, SmoothNear f x → SmoothNear g x → SmoothNear h x →
    bivectorBracket sharp f (bivectorBracket sharp g h) x +
      bivectorBracket sharp g (bivectorBracket sharp h f) x +
        bivectorBracket sharp h (bivectorBracket sharp f g) x = 0

/-- The Lie derivative `L_Y β` of a `1`-form along a vector field. -/
def lieDerivative (Y : X → X) (β : X → X →L[ℝ] ℝ) (x : X) : X →L[ℝ] ℝ :=
  fderiv ℝ β x (Y x) + (β x).comp (fderiv ℝ Y x)

/-- **The Koszul bracket** of two `1`-forms, `[α, β] = L_{π♯ α} β - L_{π♯ β} α - d (π (α, β))`, for
the bivector with the maps `π♯ = S`. -/
def koszulBracket (S : X → (X →L[ℝ] ℝ) →L[ℝ] X) (α β : X → X →L[ℝ] ℝ) (x : X) : X →L[ℝ] ℝ :=
  lieDerivative (fun z ↦ S z (α z)) β x - lieDerivative (fun z ↦ S z (β z)) α x -
    fderiv ℝ (fun z ↦ β z (S z (α z))) x

/-- The Koszul bracket at a point only depends on the forms near this point. -/
theorem koszulBracket_congr {S : X → (X →L[ℝ] ℝ) →L[ℝ] X} {α α' β β' : X → X →L[ℝ] ℝ}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 x] β') :
    koszulBracket S α β x = koszulBracket S α' β' x := by
  have field {α α' : X → X →L[ℝ] ℝ} (h : α =ᶠ[𝓝 x] α') :
      (fun z ↦ S z (α z)) =ᶠ[𝓝 x] fun z ↦ S z (α' z) := h.mono fun z hz ↦ by simp only [hz]
  have pairing : (fun z ↦ β z (S z (α z))) =ᶠ[𝓝 x] fun z ↦ β' z (S z (α' z)) := by
    filter_upwards [hα, hβ] with z a b
    rw [a, b]
  simp only [koszulBracket, lieDerivative, hα.fderiv_eq, hβ.fderiv_eq, (field hα).fderiv_eq,
    (field hβ).fderiv_eq, pairing.fderiv_eq, hα.self_of_nhds, hβ.self_of_nhds]

/-- The bracket of two covectors at a point that is defined by the derivative of the bivector: its
value on `v` is the derivative of `z ↦ π_z (a, b)` in the direction `v`. -/
def covectorBracket (S : X → (X →L[ℝ] ℝ) →L[ℝ] X) (x : X) (a b : X →L[ℝ] ℝ) : X →L[ℝ] ℝ :=
  b.comp ((fderiv ℝ S x).flip a)

theorem covectorBracket_apply (S : X → (X →L[ℝ] ℝ) →L[ℝ] X) (x : X) (a b : X →L[ℝ] ℝ) (v : X) :
    covectorBracket S x a b v = b (fderiv ℝ S x v a) := rfl

/-! ### Smoothness -/

private theorem smoothNear_covectorBracket {S : X → (X →L[ℝ] ℝ) →L[ℝ] X} {α β : X → X →L[ℝ] ℝ}
    (hS : SmoothNear S x) (hα : SmoothNear α x) (hβ : SmoothNear β x) :
    SmoothNear (fun z ↦ covectorBracket S z (α z) (β z)) x := by
  filter_upwards [hS.fderiv, hα, hβ] with z s a b
  exact b.clm_comp (((ContinuousLinearMap.flipₗᵢ ℝ X (X →L[ℝ] ℝ) X).toContinuousLinearEquiv
    |>.contDiff.contDiffAt.comp z s).clm_apply a)

namespace PoissonBivector

variable (P : PoissonBivector U)

theorem smoothNear_sharp (hx : x ∈ U) : SmoothNear P.sharp x :=
  .of_contDiffOn P.contDiffOn_sharp U.isOpen hx

/-! ### The identities at a point -/

theorem apply_sharp (hx : x ∈ U) (a b : X →L[ℝ] ℝ) : b (P.sharp x a) = -a (P.sharp x b) := by
  have zero := P.apply_self x hx (a + b)
  simp only [map_add, _root_.add_apply, P.apply_self x hx, zero_add, add_zero] at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- The derivative of the function `z ↦ π_z (a, b)`. -/
private theorem hasFDerivAt_pairing (hx : x ∈ U) (a b : X →L[ℝ] ℝ) :
    HasFDerivAt (fun z ↦ b (P.sharp z a)) (covectorBracket P.sharp x a b) x := by
  have h := (P.smoothNear_sharp hx).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  refine (b.hasFDerivAt.comp x h).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [covectorBracket]

/-- The derivative of the bivector is alternating. -/
theorem apply_fderiv_sharp (hx : x ∈ U) (a b : X →L[ℝ] ℝ) (v : X) :
    b (fderiv ℝ P.sharp x v a) = -a (fderiv ℝ P.sharp x v b) := by
  have zero : (fun z ↦ b (P.sharp z a) + a (P.sharp z b)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    rw [P.apply_sharp hz, neg_add_cancel]
  have sum := ((P.hasFDerivAt_pairing hx a b).add (P.hasFDerivAt_pairing hx b a)).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq zero)
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun sum v)

/-- The bracket of two covectors at a point is the differential of their Poisson bracket, as linear
functions. -/
theorem covectorBracket_eq_fderiv (hx : x ∈ U) (a b : X →L[ℝ] ℝ) :
    covectorBracket P.sharp x a b = fderiv ℝ (bivectorBracket P.sharp a b) x := by
  have bracket : bivectorBracket P.sharp a b = fun z ↦ b (P.sharp z a) := by
    funext z
    rw [bivectorBracket, a.fderiv, b.fderiv]
  rw [bracket, (P.hasFDerivAt_pairing hx a b).fderiv]

/-- The Jacobi identity for the linear functions. -/
theorem jacobi_covectors (hx : x ∈ U) (a b c : X →L[ℝ] ℝ) :
    c (fderiv ℝ P.sharp x (P.sharp x a) b) + a (fderiv ℝ P.sharp x (P.sharp x b) c) +
      b (fderiv ℝ P.sharp x (P.sharp x c) a) = 0 := by
  have value (a b c : X →L[ℝ] ℝ) :
      bivectorBracket P.sharp a (bivectorBracket P.sharp b c) x =
        c (fderiv ℝ P.sharp x (P.sharp x a) b) := by
    rw [bivectorBracket, a.fderiv, ← P.covectorBracket_eq_fderiv hx, covectorBracket_apply]
  have jacobi := P.jacobi x hx a b c (.of_contDiff a.contDiff) (.of_contDiff b.contDiff)
    (.of_contDiff c.contDiff)
  rwa [value, value, value] at jacobi

/-! ### The Koszul bracket -/

variable {α β γ : X → X →L[ℝ] ℝ}

/-- The derivative of the field `π♯ α`. -/
private theorem hasFDerivAt_sharp_apply (hx : x ∈ U) (hα : DifferentiableAt ℝ α x) :
    HasFDerivAt (fun z ↦ P.sharp z (α z))
      ((P.sharp x).comp (fderiv ℝ α x) + (fderiv ℝ P.sharp x).flip (α x)) x :=
  (P.smoothNear_sharp hx).differentiableAt.hasFDerivAt.clm_apply hα.hasFDerivAt

/-- **A formula for the Koszul bracket** in terms of the derivatives of the forms and of the
bivector. In particular, at a point where the forms are in the kernel of `π♯`, the bracket only
depends on their values at this point. -/
theorem koszulBracket_eq (hx : x ∈ U) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) :
    koszulBracket P.sharp α β x = fderiv ℝ β x (P.sharp x (α x)) -
      fderiv ℝ α x (P.sharp x (β x)) + covectorBracket P.sharp x (α x) (β x) := by
  ext v
  have pairing := hβ.hasFDerivAt.clm_apply (P.hasFDerivAt_sharp_apply hx hα)
  rw [koszulBracket, lieDerivative, lieDerivative, (P.hasFDerivAt_sharp_apply hx hα).fderiv,
    (P.hasFDerivAt_sharp_apply hx hβ).fderiv, pairing.fderiv]
  simp only [covectorBracket, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add]
  rw [P.apply_sharp hx (fderiv ℝ β x v) (α x), P.apply_fderiv_sharp hx (β x) (α x)]
  ring

/-- The formula for the bracket holds near the point. -/
private theorem koszulBracket_near (hx : x ∈ U) (hα : SmoothNear α x) (hβ : SmoothNear β x) :
    koszulBracket P.sharp α β =ᶠ[𝓝 x] fun z ↦ fderiv ℝ β z (P.sharp z (α z)) -
      fderiv ℝ α z (P.sharp z (β z)) + covectorBracket P.sharp z (α z) (β z) := by
  filter_upwards [U.isOpen.mem_nhds hx, hα.eventually, hβ.eventually] with z hz a b
  exact P.koszulBracket_eq hz a.differentiableAt b.differentiableAt

/-- The Koszul bracket of smooth forms is smooth. -/
theorem smoothNear_koszulBracket (hx : x ∈ U) (hα : SmoothNear α x) (hβ : SmoothNear β x) :
    SmoothNear (koszulBracket P.sharp α β) x := by
  have hS := P.smoothNear_sharp hx
  exact (((hβ.fderiv_apply (hS.clm_apply hα)).sub (hα.fderiv_apply (hS.clm_apply hβ))).add
    (smoothNear_covectorBracket hS hα hβ)).congr (P.koszulBracket_near hx hα hβ)

/-- The bracket of the differentials of two functions is the differential of their bracket. -/
theorem koszulBracket_fderiv (hx : x ∈ U) {g h : X → ℝ} (hg : SmoothNear g x)
    (hh : SmoothNear h x) :
    koszulBracket P.sharp (fderiv ℝ g) (fderiv ℝ h) x =
      fderiv ℝ (bivectorBracket P.sharp g h) x := by
  rw [P.koszulBracket_eq hx hg.fderiv.differentiableAt hh.fderiv.differentiableAt]
  have pairing := hh.fderiv.differentiableAt.hasFDerivAt.clm_apply
    (P.hasFDerivAt_sharp_apply hx hg.fderiv.differentiableAt)
  refine Eq.trans ?_ pairing.fderiv.symm
  ext v
  have symm {f : X → ℝ} (hf : SmoothNear f x) (v w : X) :
      fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp) v w
  simp only [covectorBracket, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add]
  rw [symm hh, symm hg, P.apply_sharp hx (fderiv ℝ (fderiv ℝ g) x v) (fderiv ℝ h x)]
  ring

/-- The Koszul bracket is additive in the second argument. -/
theorem koszulBracket_add (hx : x ∈ U) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (hγ : DifferentiableAt ℝ γ x) :
    koszulBracket P.sharp α (fun z ↦ β z + γ z) x =
      koszulBracket P.sharp α β x + koszulBracket P.sharp α γ x := by
  rw [P.koszulBracket_eq hx hα (hβ.fun_add hγ), P.koszulBracket_eq hx hα hβ,
    P.koszulBracket_eq hx hα hγ, fderiv_fun_add hβ hγ]
  ext v
  simp [covectorBracket]
  ring

/-- The Koszul bracket is skew symmetric. -/
theorem koszulBracket_skew (hx : x ∈ U) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) :
    koszulBracket P.sharp α β x = -koszulBracket P.sharp β α x := by
  rw [P.koszulBracket_eq hx hα hβ, P.koszulBracket_eq hx hβ hα]
  ext v
  have skew := P.apply_fderiv_sharp hx (α x) (β x) v
  simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply, covectorBracket_apply]
  linarith

/-- The Koszul bracket is alternating. -/
theorem koszulBracket_self (hx : x ∈ U) (hα : DifferentiableAt ℝ α x) :
    koszulBracket P.sharp α α x = 0 := by
  rw [P.koszulBracket_eq hx hα hα, sub_self, zero_add]
  ext v
  have skew := P.apply_fderiv_sharp hx (α x) (α x) v
  rw [covectorBracket_apply, _root_.zero_apply]
  linarith

/-- **The Leibniz rule** `[α, f β] = f [α, β] + df (π♯ α) β`. -/
theorem koszulBracket_smul (hx : x ∈ U) {f : X → ℝ} (hα : DifferentiableAt ℝ α x)
    (hf : DifferentiableAt ℝ f x) (hβ : DifferentiableAt ℝ β x) :
    koszulBracket P.sharp α (fun z ↦ f z • β z) x =
      f x • koszulBracket P.sharp α β x + fderiv ℝ f x (P.sharp x (α x)) • β x := by
  rw [P.koszulBracket_eq hx hα (hf.fun_smul hβ), P.koszulBracket_eq hx hα hβ, fderiv_fun_smul hf hβ]
  ext v
  simp [covectorBracket]
  ring

/-- **The anchor is compatible with the brackets**: `π♯ [α, β] = [π♯ α, π♯ β]`. -/
theorem sharp_koszulBracket (hx : x ∈ U) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) :
    P.sharp x (koszulBracket P.sharp α β x) =
      lieBracket ℝ (fun z ↦ P.sharp z (α z)) (fun z ↦ P.sharp z (β z)) x := by
  rw [P.koszulBracket_eq hx hα hβ, lieBracket, (P.hasFDerivAt_sharp_apply hx hα).fderiv,
    (P.hasFDerivAt_sharp_apply hx hβ).fderiv]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun c ↦ ?_
  have jacobi := P.jacobi_covectors hx (α x) (β x) c
  have skew := P.apply_sharp hx (covectorBracket P.sharp x (α x) (β x)) c
  have skew' := P.apply_fderiv_sharp hx c (α x) (P.sharp x (β x))
  rw [covectorBracket_apply] at skew
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    map_add, map_sub]
  linear_combination skew - jacobi + skew'

/-! ### The Jacobi identity -/

/-- The value of `π♯ [α, β]` in terms of the derivatives of the forms and of the bivector. -/
private theorem sharp_koszulBracket_eq (hx : x ∈ U) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) :
    P.sharp x (koszulBracket P.sharp α β x) =
      P.sharp x (fderiv ℝ β x (P.sharp x (α x))) + fderiv ℝ P.sharp x (P.sharp x (α x)) (β x) -
        (P.sharp x (fderiv ℝ α x (P.sharp x (β x))) +
          fderiv ℝ P.sharp x (P.sharp x (β x)) (α x)) := by
  rw [P.sharp_koszulBracket hx hα hβ, lieBracket, (P.hasFDerivAt_sharp_apply hx hα).fderiv,
    (P.hasFDerivAt_sharp_apply hx hβ).fderiv]
  rfl

/-- The derivative of the Koszul bracket of two forms, evaluated on a vector. -/
private theorem fderiv_koszulBracket_apply (hx : x ∈ U) (hα : SmoothNear α x)
    (hβ : SmoothNear β x) (w v : X) :
    fderiv ℝ (koszulBracket P.sharp α β) x w v =
      fderiv ℝ (fderiv ℝ β) x w (P.sharp x (α x)) v +
        fderiv ℝ β x (P.sharp x (fderiv ℝ α x w) + fderiv ℝ P.sharp x w (α x)) v -
      (fderiv ℝ (fderiv ℝ α) x w (P.sharp x (β x)) v +
        fderiv ℝ α x (P.sharp x (fderiv ℝ β x w) + fderiv ℝ P.sharp x w (β x)) v) +
      (fderiv ℝ β x w (fderiv ℝ P.sharp x v (α x)) +
        β x (fderiv ℝ P.sharp x v (fderiv ℝ α x w)) +
          β x (fderiv ℝ (fderiv ℝ P.sharp) x w v (α x))) := by
  have hS := (P.smoothNear_sharp hx).fderiv.differentiableAt.hasFDerivAt
  have dα := hα.differentiableAt
  have dβ := hβ.differentiableAt
  have first := (hβ.fderiv.differentiableAt.hasFDerivAt.clm_apply
    (P.hasFDerivAt_sharp_apply hx dα)).clm_apply (hasFDerivAt_const v x)
  have second := (hα.fderiv.differentiableAt.hasFDerivAt.clm_apply
    (P.hasFDerivAt_sharp_apply hx dβ)).clm_apply (hasFDerivAt_const v x)
  have third := dβ.hasFDerivAt.clm_apply
    ((hS.clm_apply (hasFDerivAt_const v x)).clm_apply dα.hasFDerivAt)
  have left := ((P.smoothNear_koszulBracket hx hα hβ).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).congr_of_eventuallyEq
      ((P.koszulBracket_near hx hα hβ).symm.mono fun z hz ↦ congrArg (· v) hz)
  have eq := DFunLike.congr_fun (left.unique ((first.sub second).add third)) w
  simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, map_add] at eq ⊢
  rw [eq]
  ring

/-- The second derivative of the bivector is alternating. -/
private theorem apply_fderiv_fderiv_sharp (hx : x ∈ U) (a b : X →L[ℝ] ℝ) (w v : X) :
    b (fderiv ℝ (fderiv ℝ P.sharp) x w v a) = -a (fderiv ℝ (fderiv ℝ P.sharp) x w v b) := by
  have hS := (P.smoothNear_sharp hx).fderiv.differentiableAt.hasFDerivAt
  have term (a b : X →L[ℝ] ℝ) : ∃ L : X →L[ℝ] ℝ,
      HasFDerivAt (fun z ↦ b (fderiv ℝ P.sharp z v a)) L x ∧
        ∀ w, L w = b (fderiv ℝ (fderiv ℝ P.sharp) x w v a) :=
    ⟨_, b.hasFDerivAt.comp x ((hS.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const a x)), fun w ↦ by simp⟩
  obtain ⟨L₁, h₁, e₁⟩ := term a b
  obtain ⟨L₂, h₂, e₂⟩ := term b a
  have zero : (fun z ↦ b (fderiv ℝ P.sharp z v a) + a (fderiv ℝ P.sharp z v b)) =ᶠ[𝓝 x]
      fun _ ↦ 0 := by
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    rw [P.apply_fderiv_sharp hz, neg_add_cancel]
  have sum := DFunLike.congr_fun ((h₁.fun_add h₂).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq zero)) w
  rw [_root_.add_apply, e₁, e₂] at sum
  exact eq_neg_of_add_eq_zero_left sum

/-- The derivative of one of the terms in the Jacobi identity for the linear functions. -/
private theorem exists_hasFDerivAt_term (hx : x ∈ U) (a b c : X →L[ℝ] ℝ) :
    ∃ L : X →L[ℝ] ℝ, HasFDerivAt (fun z ↦ c (fderiv ℝ P.sharp z (P.sharp z a) b)) L x ∧
      ∀ v, L v = c (fderiv ℝ (fderiv ℝ P.sharp) x v (P.sharp x a) b) +
        c (fderiv ℝ P.sharp x (fderiv ℝ P.sharp x v a) b) := by
  have hS := P.smoothNear_sharp hx
  have inner : HasFDerivAt (fun z ↦ P.sharp z a) ((fderiv ℝ P.sharp x).flip a) x := by
    simpa using hS.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have middle := (hS.fderiv.differentiableAt.hasFDerivAt.clm_apply inner).clm_apply
    (hasFDerivAt_const b x)
  refine ⟨_, c.hasFDerivAt.comp x middle, fun v ↦ ?_⟩
  simp [add_comm]

/-- The derivative of the Jacobi identity for the linear functions in the direction `v`. -/
private theorem jacobi_fderiv (hx : x ∈ U) (a b c : X →L[ℝ] ℝ) (v : X) :
    c (fderiv ℝ (fderiv ℝ P.sharp) x v (P.sharp x a) b) +
        c (fderiv ℝ P.sharp x (fderiv ℝ P.sharp x v a) b) +
      (a (fderiv ℝ (fderiv ℝ P.sharp) x v (P.sharp x b) c) +
        a (fderiv ℝ P.sharp x (fderiv ℝ P.sharp x v b) c)) +
      (b (fderiv ℝ (fderiv ℝ P.sharp) x v (P.sharp x c) a) +
        b (fderiv ℝ P.sharp x (fderiv ℝ P.sharp x v c) a)) = 0 := by
  obtain ⟨L₁, h₁, e₁⟩ := P.exists_hasFDerivAt_term hx a b c
  obtain ⟨L₂, h₂, e₂⟩ := P.exists_hasFDerivAt_term hx b c a
  obtain ⟨L₃, h₃, e₃⟩ := P.exists_hasFDerivAt_term hx c a b
  have zero : (fun z ↦ c (fderiv ℝ P.sharp z (P.sharp z a) b) +
      a (fderiv ℝ P.sharp z (P.sharp z b) c) + b (fderiv ℝ P.sharp z (P.sharp z c) a)) =ᶠ[𝓝 x]
        fun _ ↦ 0 := by
    filter_upwards [U.isOpen.mem_nhds hx] with z hz using P.jacobi_covectors hz a b c
  have sum := DFunLike.congr_fun (((h₁.fun_add h₂).fun_add h₃).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq zero)) v
  rwa [_root_.add_apply, _root_.add_apply, e₁, e₂, e₃] at sum

/-- **The Jacobi identity** of the Koszul bracket,
`[α, [β, γ]] = [[α, β], γ] + [β, [α, γ]]`. -/
theorem koszulBracket_jacobi (hx : x ∈ U) (hα : SmoothNear α x) (hβ : SmoothNear β x)
    (hγ : SmoothNear γ x) :
    koszulBracket P.sharp α (koszulBracket P.sharp β γ) x =
      koszulBracket P.sharp (koszulBracket P.sharp α β) γ x +
        koszulBracket P.sharp β (koszulBracket P.sharp α γ) x := by
  have dα := hα.differentiableAt
  have dβ := hβ.differentiableAt
  have dγ := hγ.differentiableAt
  rw [P.koszulBracket_eq hx dα (P.smoothNear_koszulBracket hx hβ hγ).differentiableAt,
    P.koszulBracket_eq hx (P.smoothNear_koszulBracket hx hα hβ).differentiableAt dγ,
    P.koszulBracket_eq hx dβ (P.smoothNear_koszulBracket hx hα hγ).differentiableAt,
    P.sharp_koszulBracket_eq hx dα dβ, P.sharp_koszulBracket_eq hx dα dγ,
    P.sharp_koszulBracket_eq hx dβ dγ]
  ext v
  simp only [_root_.sub_apply, _root_.add_apply, covectorBracket_apply,
    P.fderiv_koszulBracket_apply hx hα hβ, P.fderiv_koszulBracket_apply hx hα hγ,
    P.fderiv_koszulBracket_apply hx hβ hγ]
  rw [P.koszulBracket_eq hx dα dβ, P.koszulBracket_eq hx dα dγ, P.koszulBracket_eq hx dβ dγ]
  simp only [_root_.sub_apply, _root_.add_apply, covectorBracket_apply, map_add, map_sub]
  -- the second derivatives are symmetric, and the bivector and its derivatives are alternating
  have symm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} (hf : SmoothNear f x)
      (v w : X) : fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp) v w
  have hS := P.smoothNear_sharp hx
  have s₁ := DFunLike.congr_fun (symm hγ (P.sharp x (α x)) (P.sharp x (β x))) v
  have s₂ := DFunLike.congr_fun (symm hβ (P.sharp x (γ x)) (P.sharp x (α x))) v
  have s₃ := DFunLike.congr_fun (symm hα (P.sharp x (β x)) (P.sharp x (γ x))) v
  have k₁ := P.apply_fderiv_sharp hx (fderiv ℝ α x (P.sharp x (γ x))) (β x) v
  have k₂ := P.apply_fderiv_sharp hx (covectorBracket P.sharp x (α x) (β x)) (γ x) v
  have k₃ := P.apply_fderiv_fderiv_sharp hx (α x) (γ x) (P.sharp x (β x)) v
  have k₄ := P.apply_fderiv_sharp hx (α x) (γ x) (fderiv ℝ P.sharp x v (β x))
  have jacobi := P.jacobi_fderiv hx (α x) (β x) (γ x) v
  rw [symm hS v (P.sharp x (α x)), symm hS v (P.sharp x (β x)),
    symm hS v (P.sharp x (γ x))] at jacobi
  rw [covectorBracket_apply] at k₂
  linear_combination s₁ + s₂ + s₃ + k₁ - k₂ - k₃ - k₄ + jacobi

end PoissonBivector

end Resolution
