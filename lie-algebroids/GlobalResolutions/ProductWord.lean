module

public import GlobalResolutions.KernelIntegral
public import GlobalResolutions.OrderedProduct
public import GlobalResolutions.ParameterMeasurable

@[expose] public section

/-!
# Kernel integrands made from ordered products

A fixed finite sum permits different contractions of the input forms.
The linear maps encode signs and output components. Products preserve
the order of the slots, including for matrix coefficients.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E A F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} {N d : ℕ}

/-- Only factor values are required to be measurable in the integration variables. -/
structure ProductWord (U : Set E) (A F J : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (N d : ℕ) where
  output : J → A →L[ℝ] F
  slot : J → Fin N → E → Times N × Times d → A
  smooth : ∀ j i, ∀ᵐ t ∂measure N d, ContDiffOn ℝ ∞ (fun x => slot j i x t) U
  measurable : ∀ j i x, x ∈ U → AEStronglyMeasurable (slot j i x) (measure N d)

namespace ProductWord

omit [NormedAlgebra ℝ A] in
private theorem ordered_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin N → Ω → A} (h : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (orderedProduct f) μ := by
  change AEStronglyMeasurable (fun t => (List.ofFn fun i => f i t).prod) μ
  induction N with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact aestronglyMeasurable_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (ih (f := fun i => f i.succ) fun i => h i.succ)

variable [Fintype J] (w : ProductWord U A F J N d)

/-- The value before integration over the ordered times and cube. -/
def value (x : E) (t : Times N × Times d) : F :=
  ∑ j, w.output j (orderedProduct (fun i y => w.slot j i y t) x)

theorem smooth_all :
    ∀ᵐ t ∂measure N d, ∀ j i, ContDiffOn ℝ ∞ (fun x => w.slot j i x t) U :=
  ae_all_iff.mpr fun j => ae_all_iff.mpr (w.smooth j)

theorem smooth_value :
    ∀ᵐ t ∂measure N d, ContDiffOn ℝ ∞ (fun x => w.value x t) U := by
  filter_upwards [w.smooth_all] with t ht
  exact ContDiffOn.sum fun j _ => (w.output j).contDiff.comp_contDiffOn
    (contDiffOn_orderedProduct (ht j))

theorem measurable_value (x : E) (hx : x ∈ U) :
    AEStronglyMeasurable (w.value x) (measure N d) :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (w.output j).continuous.comp_aestronglyMeasurable
      (ordered_measurable (fun i => w.measurable j i x hx))

/-- Factor control is uniform through order m for a fixed compact set K. -/
def FactorBounds (K : Set E) (m : ℕ) (R : ℝ) : Prop :=
  ∀ j i, ∀ᵐ t ∂measure N d, ∀ x ∈ K, ∀ r ≤ m,
    ‖iteratedFDeriv ℝ r (fun y => w.slot j i y t) x‖ ≤ R

/-- The coefficient from summing the output components. -/
def outputCost : ℝ := ∑ j, ‖w.output j‖ * ‖(1 : A)‖

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- The ordered integrand has measurable derivatives at each parameter. -/
def toWord (hU : IsOpen U) : Word U F N d where
  value := w.value
  smooth := w.smooth_value
  measurable := aestronglyMeasurable_iteratedFDeriv hU w.smooth_value w.measurable_value

/-- Bound the m-th derivative of the full integrand by the product estimate.
The exceptional set can be chosen before the parameter ranges over K. -/
theorem bounded (hU : IsOpen U) (hKU : K ⊆ U) {R : ℝ} {m : ℕ}
    (hR : 0 ≤ R) (hb : w.FactorBounds K m R) :
    (w.toWord hU).Bounded K m
      (w.outputCost * (1 + (N : ℝ)) ^ m * R ^ N) := by
  have hall := ae_all_iff.mpr (fun j => ae_all_iff.mpr (hb j))
  filter_upwards [w.smooth_all, hall] with t ht hbt
  intro x hx
  let g := fun j => orderedProduct (fun i y => w.slot j i y t)
  have hg (j) : ContDiffAt ℝ ∞ (g j) x :=
    (contDiffOn_orderedProduct (ht j)).contDiffAt (hU.mem_nhds (hKU hx))
  have hc (j) (_ : j ∈ Finset.univ) : ContDiffAt ℝ m (w.output j ∘ g j) x :=
    ((w.output j).contDiff.contDiffAt.comp x (hg j)).of_le (by simp)
  change ‖iteratedFDeriv ℝ m (fun y => ∑ j, (w.output j ∘ g j) y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖w.output j‖ * (‖(1 : A)‖ * (1 + (N : ℝ)) ^ m * R ^ N) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine ((w.output j).norm_iteratedFDeriv_comp_left (hg j) (by simp)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_orderedProduct hU (ht j) (hKU hx) hR (fun i => hbt j i x hx))
        (norm_nonneg _)
    _ = _ := by
      simp only [outputCost, Finset.sum_mul, mul_assoc]

end ProductWord

end GlobalResolutions.Kernel
