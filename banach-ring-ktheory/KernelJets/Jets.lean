module

public import KernelJets.TaylorCircle
public import KernelJets.TaylorFlat
public import SmoothKernels.FlatKernels
public import SmoothKernels.FormalKernels

/-!
# Taylor series of families of kernels

Let `Γ` be a subgroup of `ℝ` and `ψ` a coordinate at a point `x` of `ℝ ⧸ Γ` in the sense of
`KernelJets.Coordinates`. The Taylor coefficients at `x` of a family of kernels `K(x, u, v)` in
`kernelFamilies Γ` are the smooth kernels `K_j(u, v) = (∂/∂y)ʲ K(ψ(y), u, v) / j!` at `y = 0`
(`taylorCoeff`). They vanish outside one square, so they are the coefficients of a power series in
`formalKernels`. This defines a homomorphism of algebras `kernelTaylor ψ`. For the proof one
differentiates the product `∫ K(x, u, w) L(x, w, v) dw` under the integral sign
(`iteratedDeriv_integral`) and applies the Leibniz rule (`taylorCoeff_mul`).

For points `p i` with coordinates `ψ i` let `jets ψ` be the homomorphism with the components
`kernelTaylor (ψ i)`.

* Its kernel is the ideal of the families which are flat at the points `p i` (`jets_eq_zero_iff`).
* For finitely many different points of a circle it is surjective (`jets_surjective`).

These are the two main steps of the proof of Proposition A.5 of the paper *Negative algebraic
K-theory of smooth kernel algebras*, see `KernelJets.JetQuotient`.
-/

@[expose] public section

open Filter HUnital MeasureTheory Set SmoothKernels Topology
open scoped ContDiff Nat

namespace KernelJets

/-- Differentiation under the integral sign: the derivatives with respect to `y` of the integral of
a smooth function `f(y, w)` over the variable `w`, if `f(y, w) = 0` for `|w| > R`. -/
theorem iteratedDeriv_integral {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hR : ∀ y w, R < |w| → f (y, w) = 0) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (fun y ↦ ∫ w, f (y, w)) y = ∫ w, iteratedDeriv j (fun y ↦ f (y, w)) y := by
  induction j generalizing y with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    -- the derivative of order `j` as a function of both variables
    let g (q : ℝ × ℝ) : ℂ := iteratedDeriv j (fun y ↦ f (y, q.2)) q.1
    have hg : ContDiff ℝ ∞ g := (contDiff_iteratedDeriv_left hf j).1
    have hg₀ (y w : ℝ) (hw : w ∉ Icc (-R) R) : g (y, w) = 0 := by
      have h : (fun y ↦ f (y, w)) = fun _ ↦ 0 :=
        funext fun y ↦ hR y w (not_le.1 fun h ↦ hw (abs_le.1 h))
      change iteratedDeriv j (fun y ↦ f (y, w)) y = 0
      rw [h]
      simp
    have hi (F : ℝ → ℂ) (hF : ∀ w ∉ Icc (-R) R, F w = 0) : ∫ w in Icc (-R) R, F w = ∫ w, F w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hF
    have h₁ := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := fun y w ↦ g (y, w))
      (x₀ := y) univ_mem (isCompact_Icc (a := -R) (b := R)) measure_Icc_lt_top.ne subset_rfl
      (hg.of_le (by simp)).contDiffOn).hasDerivAt
    have h₂ : Continuous fun w ↦ fderiv ℝ (fun y ↦ g (y, w)) y :=
      (ContDiff.fderiv (f := fun w y ↦ g (y, w)) (g := fun _ ↦ y) (m := ∞) (n := 0)
        (hg.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const (by simp)).continuous
    rw [ContinuousLinearMap.integral_apply (h₂.integrableOn_Icc), hi _ fun w hw ↦ by
      rw [show (fun y ↦ g (y, w)) = fun _ ↦ 0 from funext fun y ↦ hg₀ y w hw]; simp] at h₁
    rw [iteratedDeriv_succ, funext ih]
    have h₃ : (fun y ↦ ∫ w, iteratedDeriv j (fun y ↦ f (y, w)) y) =
        fun y ↦ ∫ w in Icc (-R) R, g (y, w) := funext fun y ↦ (hi _ fun w hw ↦ hg₀ y w hw).symm
    rw [h₃, h₁.deriv]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change fderiv ℝ (fun y ↦ g (y, w)) y 1 = iteratedDeriv (j + 1) (fun y ↦ f (y, w)) y
    rw [iteratedDeriv_succ, fderiv_apply_one_eq_deriv]

variable {Γ : AddSubgroup ℝ} {x : ℝ ⧸ Γ}

/-- The Taylor coefficient `(∂/∂y)ʲ K(ψ(y), u, v) / j!`, at `y = 0`, of a family of kernels in the
coordinate `ψ`. It is a smooth kernel with compact support. -/
noncomputable def taylorCoeff (ψ : LocalParam Γ x) (K : kernelFamilies Γ) (j : ℕ) : lineKernels :=
  ⟨fun z ↦ iteratedDeriv j (fun y ↦ K.1 (ψ y, z)) 0 / j !, by
    have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ K.1 (ψ q.1, q.2) :=
      K.2.1.comp ((ψ.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    obtain ⟨R, hR⟩ := K.2.2
    refine ⟨((contDiff_iteratedDeriv_left h₁ j).1.comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).div_const _,
      hasCompactSupport_iff.2 ⟨R, fun u v h ↦ ?_⟩⟩
    have h₂ : (fun y ↦ K.1 (ψ y, u, v)) = fun _ ↦ 0 := funext fun y ↦ hR _ u v h
    rw [h₂]
    simp⟩

/-- The Taylor coefficients of a product are `(K L)_n = ∑_{i + j = n} K_i L_j`. -/
theorem taylorCoeff_mul (ψ : LocalParam Γ x) (K L : kernelFamilies Γ) (n : ℕ) :
    taylorCoeff ψ (K * L) n =
      ∑ q ∈ Finset.antidiagonal n, taylorCoeff ψ K q.1 * taylorCoeff ψ L q.2 := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  have hK : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ K.1 (ψ q.1, q.2) :=
    K.2.1.comp ((ψ.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ L.1 (ψ q.1, q.2) :=
    L.2.1.comp ((ψ.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hKw (w : ℝ) : ContDiff ℝ ∞ fun y ↦ K.1 (ψ y, u, w) :=
    hK.comp (contDiff_id.prodMk contDiff_const)
  have hLw (w : ℝ) : ContDiff ℝ ∞ fun y ↦ L.1 (ψ y, w, v) :=
    hL.comp (contDiff_id.prodMk contDiff_const)
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ K.1 (ψ q.1, u, q.2) * L.1 (ψ q.1, q.2, v) :=
    (hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).mul
      (hL.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  obtain ⟨R, hR⟩ := K.2.2
  rw [lineKernels.sum_apply]
  change iteratedDeriv n (fun y ↦ ∫ w, K.1 (ψ y, u, w) * L.1 (ψ y, w, v)) 0 / (n ! : ℂ) =
    ∑ q ∈ Finset.antidiagonal n,
      ∫ w, (taylorCoeff ψ K q.1).1 (u, w) * (taylorCoeff ψ L q.2).1 (w, v)
  rw [iteratedDeriv_integral hf (R := R) fun y w hw ↦ by rw [hR _ _ _ (.inr hw), zero_mul],
    ← integral_finsetSum _ fun q _ ↦ lineKernels.integrable_mul _ _ u v, ← integral_div]
  exact integral_congr_ae (.of_forall fun w ↦ iteratedDeriv_mul_div_factorial
    ((hKw w).contDiffAt.of_le (mod_cast le_top)) ((hLw w).contDiffAt.of_le (mod_cast le_top)))

theorem taylorCoeff_apply (ψ : LocalParam Γ x) (K : kernelFamilies Γ) (j : ℕ) (z : ℝ × ℝ) :
    (taylorCoeff ψ K j).1 z = iteratedDeriv j (fun y ↦ K.1 (ψ y, z)) 0 / j ! := rfl

/-- The constant coefficient at the point `x` is the kernel `K(x, ·, ·)`. -/
theorem taylorCoeff_zero (ψ : LocalParam Γ x) (K : kernelFamilies Γ) :
    taylorCoeff ψ K 0 = kernelFamilies.eval x K := by
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [taylorCoeff_apply, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact congrArg (fun x ↦ K.1 (x, z)) ψ.map_zero

/-- The Taylor series of a family of kernels in the coordinate `ψ`, as a homomorphism of algebras
from `kernelFamilies Γ` to `formalKernels`. -/
noncomputable def kernelTaylor (ψ : LocalParam Γ x) : kernelFamilies Γ →ₙₐ[ℂ] formalKernels where
  toFun K := ⟨taylorCoeff ψ K, by
    obtain ⟨R, hR⟩ := K.2.2
    refine ⟨R, fun j u v h ↦ ?_⟩
    have h₂ : (fun y ↦ K.1 (ψ y, u, v)) = fun _ ↦ 0 := funext fun y ↦ hR _ u v h
    rw [taylorCoeff_apply, h₂]
    simp⟩
  map_smul' c K := Subtype.ext (funext fun j ↦ Subtype.ext (funext fun z ↦ by
    change iteratedDeriv j (fun y ↦ c * K.1 (ψ y, z)) 0 / (j ! : ℂ) =
      c * (iteratedDeriv j (fun y ↦ K.1 (ψ y, z)) 0 / (j ! : ℂ))
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]))
  map_zero' := Subtype.ext (funext fun j ↦ Subtype.ext (funext fun z ↦ by
    change iteratedDeriv j (fun _ ↦ (0 : ℂ)) 0 / (j ! : ℂ) = 0
    simp))
  map_add' K L := Subtype.ext (funext fun j ↦ Subtype.ext (funext fun z ↦ by
    have h (K : kernelFamilies Γ) : ContDiff ℝ ∞ fun y ↦ K.1 (ψ y, z) :=
      K.2.1.comp (ψ.contDiff.prodMk contDiff_const)
    change iteratedDeriv j (fun y ↦ K.1 (ψ y, z) + L.1 (ψ y, z)) 0 / (j ! : ℂ) =
      iteratedDeriv j (fun y ↦ K.1 (ψ y, z)) 0 / (j ! : ℂ) +
        iteratedDeriv j (fun y ↦ L.1 (ψ y, z)) 0 / (j ! : ℂ)
    rw [iteratedDeriv_fun_add ((h K).contDiffAt.of_le (mod_cast le_top))
      ((h L).contDiffAt.of_le (mod_cast le_top)), add_div]))
  map_mul' K L := Subtype.ext (funext fun n ↦ taylorCoeff_mul ψ K L n)

variable {ι : Type*} {p : ι → ℝ ⧸ Γ}

/-- The Taylor series of a family of kernels at the points `p i`, in the coordinates `ψ i`. -/
noncomputable def jets (ψ : ∀ i, LocalParam Γ (p i)) :
    kernelFamilies Γ →ₙₐ[ℂ] (ι → formalKernels) where
  toFun K i := kernelTaylor (ψ i) K
  map_smul' c K := funext fun i ↦ map_smul (kernelTaylor (ψ i)) c K
  map_zero' := funext fun i ↦ map_zero (kernelTaylor (ψ i))
  map_add' K L := funext fun i ↦ map_add (kernelTaylor (ψ i)) K L
  map_mul' K L := funext fun i ↦ map_mul (kernelTaylor (ψ i)) K L

theorem jets_apply (ψ : ∀ i, LocalParam Γ (p i)) (K : kernelFamilies Γ) (i : ι) (j : ℕ)
    (z : ℝ × ℝ) : ((jets ψ K i).1 j).1 z = iteratedDeriv j (fun y ↦ K.1 (ψ i y, z)) 0 / j ! := rfl

/-- All Taylor series of `K` at the points `p i` are zero if and only if `K` belongs to the ideal of
the families of kernels which are flat at these points. -/
theorem jets_eq_zero_iff (ψ : ∀ i, LocalParam Γ (p i)) {K : kernelFamilies Γ} :
    jets ψ K = 0 ↔ K ∈ flatKernels Γ (range p) := by
  have h₁ : K ∈ flatKernels Γ (range p) ↔ ∀ i, IsFlatOn (fun q : ℝ × ℝ × ℝ ↦ K.1 (q.1, q.2))
      ({x : ℝ | (x : ℝ ⧸ Γ) = p i} ×ˢ univ) :=
    ⟨fun h i ↦ h.mono fun q hq ↦ ⟨⟨i, hq.1.symm⟩, hq.2⟩, fun h j q hq ↦ by
      obtain ⟨i, hi⟩ := hq.1
      exact h i j q ⟨hi.symm, hq.2⟩⟩
  rw [h₁, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [isFlatOn_iff_taylor (ψ i) K.2.1]
  have h₂ (j : ℕ) (z : ℝ × ℝ) : ((jets ψ K i).1 j).1 z = 0 ↔
      iteratedDeriv j (fun y ↦ K.1 (ψ i y, z)) 0 = 0 := by
    rw [jets_apply, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 j.factorial_ne_zero)]
  refine ⟨fun h j z ↦ (h₂ j z).1 ?_, fun h ↦ Subtype.ext (funext fun j ↦ Subtype.ext
    (funext fun z ↦ (h₂ j z).2 (h j z)))⟩
  rw [h]
  rfl

/-- At finitely many different points of a circle one can prescribe the Taylor series of a family of
kernels. -/
theorem jets_surjective {T : ℝ} [Fact (0 < T)] [Finite ι] {p : ι → AddCircle T}
    (hp : Function.Injective p) (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) :
    Function.Surjective (jets ψ) := by
  intro x
  choose R hR using fun i ↦ (x i).2
  obtain ⟨S, hS⟩ := Finite.exists_le R
  -- the common square which contains the supports of all coefficients
  let Q : Set (ℝ × ℝ) := Icc (-S) S ×ˢ Icc (-S) S
  have hQ {u v : ℝ} : (u, v) ∉ Q ↔ S < |u| ∨ S < |v| := by
    rw [mem_prod, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_and_or, not_le, not_le]
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨F, hF, hF₀, hFx⟩ := exists_taylor_eq hp ψ hQc (a := fun i j ↦ ((x i).1 j).1)
    (fun i j ↦ ((x i).1 j).2.1) fun i j ↦ closure_minimal (fun z hz ↦ by
      by_contra h
      exact hz (hR i j z.1 z.2 ((hQ.1 h).imp (hS i).trans_lt (hS i).trans_lt))) hQc.isClosed
  refine ⟨⟨F, hF, S, fun x u v h ↦ hF₀ x (u, v) (hQ.2 h)⟩, funext fun i ↦ Subtype.ext
    (funext fun j ↦ Subtype.ext (funext fun z ↦ hFx i j z))⟩

end KernelJets
