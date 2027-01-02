module

public import KernelJets.Scalars
public import KernelKZero.RankOne
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth kernels on a circle

Let `T > 0` and let `S¹ = ℝ ⧸ ℤ T` be the circle of length `T` with Lebesgue measure. This file
defines the algebra `circleKernels T = C^∞(S¹ × S¹)` of smooth kernels on the circle, with the
product `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`. In the paper *Negative algebraic K-theory of smooth
kernel algebras* it is denoted by `B_N` with `N = S¹`. There the kernels are half-densities, and
Lebesgue measure identifies them with functions.

For a smooth function `h` on the circle with `∫ |h|² = 1` the kernel `e_h(u, v) = h(u) conj(h(v))`
is a minimal idempotent in this algebra (`isMinimalFamily_circleRankOne`).
-/

@[expose] public section

open KernelJets MeasureTheory Set
open scoped ContDiff

namespace KernelKZero

/-- The space `C^∞(S¹ × S¹)` for the circle `S¹ = ℝ ⧸ ℤ T`. A function is smooth if the
corresponding periodic function on the plane is smooth. With the product
`(K L)(u, v) = ∫ K(u, w) L(w, v) dw` it is an algebra without unit. -/
def circleKernels (T : ℝ) : Submodule ℂ (AddCircle T × AddCircle T → ℂ) where
  carrier := {K | ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ K (p.1, p.2)}
  add_mem' {K L} hK hL :=
    (ContDiff.add hK hL : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ K (p.1, p.2) + L (p.1, p.2))
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ ↦ (0 : ℂ))
  smul_mem' c K hK :=
    (ContDiff.const_smul c hK : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ c • K (p.1, p.2))

/-- The algebra of the smooth complex functions on the circle `ℝ ⧸ ℤ T`. -/
abbrev circleFunctions (T : ℝ) : Subalgebra ℂ (AddCircle T → ℂ) :=
  smoothFunctions (AddSubgroup.zmultiples T)

variable {T : ℝ}

theorem mem_circleKernels {K : AddCircle T × AddCircle T → ℂ} :
    K ∈ circleKernels T ↔ ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ K (p.1, p.2) := .rfl

theorem continuous_circleKernel (K : circleKernels T) : Continuous K.1 := by
  have h : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle T) ((↑) : ℝ → AddCircle T)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  exact h.continuous_comp_iff.1 (mem_circleKernels.1 K.2).continuous

theorem continuous_circleFunction (f : circleFunctions T) : Continuous f.1 :=
  QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (mem_smoothFunctions.1 f.2).continuous

variable [hT : Fact (0 < T)]

/-- The integral over the circle is the integral over an interval of length `T`. -/
theorem integral_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddCircle T → E) :
    ∫ w, f w = ∫ w in Icc 0 T, f (w : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← AddCircle.integral_preimage T 0, zero_add]

theorem integrable_circle {f : AddCircle T → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

/-- The integral of a smooth function of `(h, w)` over `w` in the circle is smooth in `h`. -/
theorem contDiff_integral_circle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → AddCircle T → ℂ} (hf : ContDiff ℝ ∞ fun p : H × ℝ ↦ f p.1 (p.2 : ℝ)) :
    ContDiff ℝ ∞ fun h ↦ ∫ w, f h w := by
  simp only [integral_circle]
  exact ContDiff.parametric_integral (f := fun h (w : ℝ) ↦ f h w) isCompact_Icc subset_rfl
    measure_Icc_lt_top.ne hf

namespace circleKernels

variable (K L M : circleKernels T)

theorem integrable_mul (u v : AddCircle T) : Integrable fun w ↦ K.1 (u, w) * L.1 (w, v) := by
  have hK := continuous_circleKernel K
  have hL := continuous_circleKernel L
  exact integrable_circle (by fun_prop)

/-- The product `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`. -/
noncomputable instance : Mul (circleKernels T) where
  mul K L := ⟨fun p ↦ ∫ w, K.1 (p.1, w) * L.1 (w, p.2),
    contDiff_integral_circle (f := fun (p : ℝ × ℝ) w ↦ K.1 (p.1, w) * L.1 (w, p.2))
      (((mem_circleKernels.1 K.2).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
        ((mem_circleKernels.1 L.2).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))⟩

theorem mul_apply (u v : AddCircle T) : (K * L).1 (u, v) = ∫ w, K.1 (u, w) * L.1 (w, v) := rfl

omit hT in
theorem sum_apply {ι : Type*} (s : Finset ι) (K : ι → circleKernels T)
    (p : AddCircle T × AddCircle T) : (∑ i ∈ s, K i).1 p = ∑ i ∈ s, (K i).1 p := by
  rw [← Finset.sum_apply]
  exact congrFun (map_sum (circleKernels T).subtype K s) p

/-- The smooth kernels on the circle form an algebra without unit. -/
noncomputable instance : NonUnitalRing (circleKernels T) :=
  { (inferInstance : AddCommGroup (circleKernels T)) with
    mul := (· * ·)
    left_distrib := fun K L M ↦ Subtype.ext <| funext fun p ↦ by
      refine Eq.trans ?_ (integral_add (integrable_mul K L p.1 p.2) (integrable_mul K M p.1 p.2))
      exact integral_congr_ae (.of_forall fun w ↦ mul_add _ _ _)
    right_distrib := fun K L M ↦ Subtype.ext <| funext fun p ↦ by
      refine Eq.trans ?_ (integral_add (integrable_mul K M p.1 p.2) (integrable_mul L M p.1 p.2))
      exact integral_congr_ae (.of_forall fun w ↦ add_mul _ _ _)
    zero_mul := fun K ↦ Subtype.ext <| funext fun p ↦
      integral_eq_zero_of_ae (.of_forall fun w ↦ zero_mul _)
    mul_zero := fun K ↦ Subtype.ext <| funext fun p ↦
      integral_eq_zero_of_ae (.of_forall fun w ↦ mul_zero _)
    mul_assoc := fun K L M ↦ Subtype.ext <| funext fun ⟨u, v⟩ ↦ by
      have hK := continuous_circleKernel K
      have hL := continuous_circleKernel L
      have hM := continuous_circleKernel M
      have h : Integrable (Function.uncurry fun z w : AddCircle T ↦
          K.1 (u, w) * L.1 (w, z) * M.1 (z, v)) (volume.prod volume) :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      calc ∫ z, (∫ w, K.1 (u, w) * L.1 (w, z)) * M.1 (z, v) =
            ∫ z, ∫ w, K.1 (u, w) * L.1 (w, z) * M.1 (z, v) :=
          integral_congr_ae (.of_forall fun z ↦ (integral_mul_const _ _).symm)
        _ = ∫ w, ∫ z, K.1 (u, w) * L.1 (w, z) * M.1 (z, v) := integral_integral_swap h
        _ = ∫ w, K.1 (u, w) * ∫ z, L.1 (w, z) * M.1 (z, v) := by
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          simp only [mul_assoc, integral_const_mul] }

instance : IsScalarTower ℂ (circleKernels T) (circleKernels T) :=
  ⟨fun c K L ↦ Subtype.ext <| funext fun p ↦ by
    refine Eq.trans ?_ (integral_const_mul c _)
    exact integral_congr_ae (.of_forall fun w ↦ mul_assoc _ _ _)⟩

instance : SMulCommClass ℂ (circleKernels T) (circleKernels T) :=
  ⟨fun c K L ↦ Subtype.ext <| funext fun p ↦ by
    refine Eq.trans (integral_const_mul c _).symm ?_
    exact integral_congr_ae (.of_forall fun w ↦ mul_left_comm _ _ _)⟩

end circleKernels

section RankOne

omit hT

/-- The complex conjugate of a smooth function on the circle. -/
def circleConj (f : circleFunctions T) : circleFunctions T :=
  ⟨fun u ↦ star (f.1 u), Complex.conjCLE.contDiff.comp (mem_smoothFunctions.1 f.2)⟩

theorem circleConj_apply (f : circleFunctions T) (u : AddCircle T) :
    (circleConj f).1 u = star (f.1 u) := rfl

/-- The kernel `f(u) g(v)` on the circle. -/
def circleTensor (f g : circleFunctions T) : circleKernels T := ⟨fun p ↦ f.1 p.1 * g.1 p.2,
  ((mem_smoothFunctions.1 f.2).comp contDiff_fst).mul
    ((mem_smoothFunctions.1 g.2).comp contDiff_snd)⟩

theorem circleTensor_apply (f g : circleFunctions T) (p : AddCircle T × AddCircle T) :
    (circleTensor f g).1 p = f.1 p.1 * g.1 p.2 := rfl

/-- The kernel `e_h(u, v) = h(u) conj(h(v))` on the circle. -/
def circleRankOne (h : circleFunctions T) : circleKernels T := circleTensor h (circleConj h)

theorem circleRankOne_apply (h : circleFunctions T) (u v : AddCircle T) :
    (circleRankOne h).1 (u, v) = h.1 u * star (h.1 v) := rfl

include hT

theorem circleTensor_mul (f g f' g' : circleFunctions T) :
    circleTensor f g * circleTensor f' g' = (∫ u, g.1 u * f'.1 u) • circleTensor f g' := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  rw [circleKernels.mul_apply]
  change _ = (∫ u, g.1 u * f'.1 u) * (f.1 u * g'.1 v)
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [circleTensor_apply]
  ring

/-- The function `∫ K(u, w) f(w) dw` for a smooth kernel `K` and a smooth function `f` on the
circle. -/
noncomputable def circleApply (K : circleKernels T) (f : circleFunctions T) : circleFunctions T :=
  ⟨fun u ↦ ∫ w, K.1 (u, w) * f.1 w,
    contDiff_integral_circle (f := fun (u : ℝ) w ↦ K.1 (u, w) * f.1 w)
      ((mem_circleKernels.1 K.2).mul ((mem_smoothFunctions.1 f.2).comp contDiff_snd))⟩

theorem mul_circleTensor (K : circleKernels T) (f g : circleFunctions T) :
    K * circleTensor f g = circleTensor (circleApply K f) g := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  rw [circleKernels.mul_apply]
  change _ = (∫ w, K.1 (u, w) * f.1 w) * g.1 v
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [circleTensor_apply]
  ring

variable {h : circleFunctions T}

theorem integral_circleConj_mul (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    ∫ u, (circleConj h).1 u * h.1 u = 1 := integral_star_mul_self hh

theorem circleRankOne_ne_zero (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) : circleRankOne h ≠ 0 := fun h₀ ↦ by
  obtain ⟨u, hu⟩ := exists_mul_star_ne_zero hh
  exact hu (congrFun (congrArg Subtype.val h₀) (u, u))

theorem isIdempotentElem_circleRankOne (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    IsIdempotentElem (circleRankOne h) :=
  isIdempotentElem_tensor (B := fun f g ↦ ∫ u, f.1 u * g.1 u) circleTensor_mul
    (integral_circleConj_mul hh)

theorem isMinimalFamily_circleRankOne (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    IsMinimalFamily fun _ : Unit ↦ circleRankOne h :=
  isMinimalFamily_tensor (B := fun f g ↦ ∫ u, f.1 u * g.1 u) circleTensor_mul mul_circleTensor
    (integral_circleConj_mul hh) (circleRankOne_ne_zero hh)

theorem circleTensor_mem_finiteRank (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) (f g : circleFunctions T) :
    circleTensor f g ∈ finiteRank fun _ : Unit ↦ circleRankOne h :=
  tensor_mem_finiteRank (B := fun f g ↦ ∫ u, f.1 u * g.1 u) circleTensor_mul
    (integral_circleConj_mul hh) f g

end RankOne

end KernelKZero
