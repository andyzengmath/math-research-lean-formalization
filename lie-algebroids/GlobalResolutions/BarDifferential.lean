module

public import GlobalResolutions.BarForms
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# Relative exterior differentiation in a bar word

We differentiate only along the ordered simplex. Its corners admit unique
derivatives within the simplex, so each local smooth extension gives the
same answer there. The external parameter set can be arbitrary.
-/

open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar

theorem convex_ordered (p : ℕ) : Convex ℝ (ordered p) := by
  have hc : Convex ℝ (cube p) := convex_pi fun _ _ => convex_Icc _ _
  intro x hx y hy a b ha hb hab
  exact ⟨hc hx.1 hy.1 ha hb hab, (hx.2.const_smul ha).add (hy.2.const_smul hb)⟩

/-- The strict inequalities hold around a strictly decreasing tuple in
the open cube, including the empty tuple in dimension zero. -/
theorem interior_ordered_nonempty (p : ℕ) : (interior (ordered p)).Nonempty := by
  let x : Times p := fun i => ((i.val : ℝ) + 1 + 1)⁻¹
  have hc (i : Fin p) : ContinuousAt (fun y : Times p => y i) x :=
    (continuous_apply i).continuousAt
  have hcube : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_all.mpr fun i => (hc i) (isOpen_Ioo.mem_nhds ?_)
    dsimp [x]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (by positivity))⟩
  have hdec : ∀ᶠ y in 𝓝 x, StrictAnti y := by
    simp only [StrictAnti, eventually_all]
    intro i j hij
    apply (hc j).eventually_lt (hc i)
    dsimp [x]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (add_lt_add_left (add_lt_add_left (Nat.cast_lt.mpr hij) _) _)
  refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hcube, hdec] with y hy hy'
  exact ⟨fun i _ => Ioo_subset_Icc_self (hy i), hy'.antitone⟩

theorem uniqueDiffOn_ordered (p : ℕ) : UniqueDiffOn ℝ (ordered p) :=
  uniqueDiffOn_convex (convex_ordered p) (interior_ordered_nonempty p)

variable {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {p a : ℕ}

/-- Ordinary exterior differential with the first variable fixed. -/
def exteriorDerivative (f : Form E A p a) : Form E A p (a + 1) :=
  fun y => extDerivWithin (fun t => f (y.1, t)) (ordered p) y.2

/-- A zero-form contributes the derivative of its coefficient in every
simplex direction, even at a face. -/
theorem exteriorDerivative_zero_form (f : Form E A p 0) (u : E)
    {t : Times p} (ht : t ∈ ordered p) :
    exteriorDerivative f (u, t) =
      ofSubsingleton ℝ (Times p) A (0 : Fin 1)
        (fderivWithin ℝ (fun s => f (u, s) ![]) (ordered p) t) := by
  have e : (fun s => f (u, s)) =
      (fun s => constOfIsEmpty ℝ (Times p) (Fin 0) (f (u, s) ![])) := by
    ext s v
    exact congrArg (fun w => f (u, s) w) (Subsingleton.elim v ![])
  simp only [exteriorDerivative, e]
  exact extDerivWithin_constOfIsEmpty _ (uniqueDiffOn_ordered p _ ht)

/-- Raise ordinary form degree by one, truncating at the simplex dimension. -/
def differential (f : Forms E A p) : Forms E A p :=
  Fin.cases (motive := fun i => Form E A p i.val) 0
    (fun i => exteriorDerivative (f i.castSucc))

@[simp] theorem differential_zero (f : Forms E A p) : differential f 0 = 0 := rfl

@[simp] theorem differential_succ (f : Forms E A p) (i : Fin p) :
    differential f i.succ = exteriorDerivative (f i.castSucc) := rfl

variable [NormedAddCommGroup E] {P : Set E}
    {f g : Form E A p a} {U : Set (E × Times p)}

private theorem eventuallyEq_slice (hU : IsOpen U) (he : EqOn f g ((P ×ˢ ordered p) ∩ U))
    {u : E} (hu : u ∈ P) {t : Times p} (h : (u, t) ∈ U) :
    (fun s => f (u, s)) =ᶠ[𝓝[ordered p] t] fun s => g (u, s) := by
  have hc : ContinuousWithinAt (fun s => (u, s)) (ordered p) t :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  filter_upwards [eventually_mem_nhdsWithin, hc (hU.mem_nhds h)] with s hs hsU
  exact he ⟨⟨hu, hs⟩, hsU⟩

variable [NormedSpace ℝ E]

/-- Any ambient extension computes the relative differential on its patch. -/
theorem exteriorDerivative_eq_extDeriv (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (he : EqOn f g ((P ×ˢ ordered p) ∩ U)) :
    EqOn (exteriorDerivative f) (fun y => extDeriv (fun t => g (y.1, t)) y.2)
      ((P ×ˢ ordered p) ∩ U) := by
  rintro ⟨u, t⟩ ⟨⟨hu, ht⟩, h⟩
  have hd : DifferentiableAt ℝ (fun s => g (u, s)) t :=
    ((hg.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).comp t
      (hasFDerivAt_prodMk_right u t).differentiableAt
  exact ((eventuallyEq_slice hU he hu h).extDerivWithin_eq_of_mem ht).trans
    (congrArg alternatizeUncurryFin (fderivWithin_eq_fderiv (uniqueDiffOn_ordered p _ ht) hd))

theorem SmoothForm.contDiffWithinAt (hf : SmoothForm P f) {u : E} (hu : u ∈ P)
    {t : Times p} (ht : t ∈ ordered p) :
    ContDiffWithinAt ℝ ∞ (fun s => f (u, s)) (ordered p) t := by
  obtain ⟨U, g, hU, h, hg, he⟩ := hf (u, t) ⟨hu, ht⟩
  have hg' : ContDiffAt ℝ ∞ (fun s => g (u, s)) t :=
    (hg.contDiffAt (hU.mem_nhds h)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  exact hg'.contDiffWithinAt.congr_of_eventuallyEq_of_mem (eventuallyEq_slice hU he hu h) ht

theorem SmoothForm.exteriorDerivative_apply (hf : SmoothForm P f) {u : E} (hu : u ∈ P)
    {t : Times p} (ht : t ∈ ordered p) (v : Fin (a + 1) → Times p) :
    exteriorDerivative f (u, t) v =
      ∑ i, (-1) ^ i.val • fderivWithin ℝ (fun s => f (u, s) (i.removeNth v))
        (ordered p) t (v i) :=
  extDerivWithin_apply ((hf.contDiffWithinAt hu ht).differentiableWithinAt (by simp))
    (uniqueDiffOn_ordered p _ ht) v

theorem SmoothForm.exteriorDerivative_exteriorDerivative (hf : SmoothForm P f) {u : E}
    (hu : u ∈ P) {t : Times p} (ht : t ∈ ordered p) :
    exteriorDerivative (exteriorDerivative f) (u, t) = 0 := by
  refine extDerivWithin_extDerivWithin_apply (hf.contDiffWithinAt hu ht)
    (by simp) (uniqueDiffOn_ordered p) ?_ ht
  rw [(convex_ordered p).closure_interior_eq_closure_of_nonempty_interior
    (interior_ordered_nonempty p)]
  exact subset_closure ht

/-- Taking the simplex partial derivative preserves joint smoothness. -/
theorem SmoothForm.exteriorDerivative (hf : SmoothForm P f) :
    SmoothForm P (exteriorDerivative f) := by
  intro y hy
  obtain ⟨U, g, hU, hyU, hg, he⟩ := hf y hy
  refine ⟨U, fun z => extDeriv (fun t => g (z.1, t)) z.2, hU, hyU, ?_,
    exteriorDerivative_eq_extDeriv hU hg he⟩
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun w : (E × Times p) × Times p => g (w.1.1, w.2)) (z, z.2) :=
    (hg.contDiffAt (hU.mem_nhds hz)).comp (z, z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd := ContDiffAt.fderiv (f := fun z : E × Times p => fun t => g (z.1, t))
    (g := Prod.snd) (x₀ := z) (m := ∞) h contDiffAt_snd (by simp)
  exact hd.contDiffWithinAt.continuousLinearMap_comp (alternatizeUncurryFinCLM ℝ (Times p) A)

theorem SmoothForms.differential {f : Forms E A p} (hf : SmoothForms P f) :
    SmoothForms P (differential f) := by
  intro i
  cases i using Fin.cases with
  | zero => exact smoothForm_zero
  | succ i => exact (hf i.castSucc).exteriorDerivative

end GlobalResolutions.Kernel.Bar
