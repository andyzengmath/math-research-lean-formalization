module

public import GlobalResolutions.BarExtension
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Radial primitives of closed one-forms through simplex faces

A one-form is a field of continuous linear functionals. The primitive
integrates along the straight segment from a fixed base point. Computing
its derivative in an open extension requires symmetry of the derivative
only on that segment.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

abbrev OneForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V → V →L[ℝ] ℝ

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior derivative on two constant directions, within the simplex. -/
def curl (S : Set V) (form : OneForm V) (x v w : V) : ℝ :=
  fderivWithin ℝ form S x v w - fderivWithin ℝ form S x w v

/-- Radial Poincaré operator on a one-form. -/
def radial (a : V) (form : OneForm V) (x : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, form (a + t • (x - a)) (x - a)

@[simp] theorem radial_self (a : V) (form : OneForm V) : radial a form a = 0 := by
  simp [radial]


variable {U S : Set V} {a x : V} {form : OneForm V}

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
/-- An open neighborhood of all parameter values whose entire segment
lies in the open domain of an extension. -/
theorem open_tube {f : E × ℝ → V} (hf : Continuous f) (hU : IsOpen U) :
    IsOpen {x | ∀ t ∈ Icc (0 : ℝ) 1, f (x, t) ∈ U} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have inc : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ f ⁻¹' U := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain rfl : y = x := hy
    exact hx t ht
  obtain ⟨s, t, hs, _, hx', ht, h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hf) inc
  exact ⟨s, fun _ hy _ hu => h ⟨hy, ht hu⟩, hs, hx' (mem_singleton x)⟩

/-- A common smooth extension on the parameter-simplex product gives a
joint extension of the primitive through all faces and parameter corners. -/
theorem radial_extends {P : Set E} {F : E × V → V →L[ℝ] ℝ} (cv : Convex ℝ S)
    (hf : Extends (P ×ˢ S) F) (ha : a ∈ S) :
    Extends (P ×ˢ S) (fun z => radial a (fun t => F (z.1, t)) z.2) := by
  obtain ⟨U, g, hU, hin, hg, he⟩ := hf
  let path := fun p : (E × V) × ℝ => (p.1.1, a + p.2 • (p.1.2 - a))
  let W := {z | ∀ s ∈ Icc (0 : ℝ) 1, path (z, s) ∈ U}
  have hp : ContDiff ℝ ∞ path := by unfold path; fun_prop
  have hW : IsOpen W := open_tube hp.continuous hU
  have inc : P ×ˢ S ⊆ W := fun _ hz _ hs => hin ⟨hz.1, cv.add_smul_sub_mem ha hz.2 hs⟩
  let G := fun (z : E × V) (s : ℝ) => g (path (z, s)) (z.2 - a)
  have maps : MapsTo path (W ×ˢ Icc 0 1) U := fun p h => h.1 p.2 h.2
  have hG : ContDiffOn ℝ ∞ G.uncurry (W ×ˢ Icc 0 1) :=
    (hg.comp hp.contDiffOn maps).clm_apply
      (contDiffOn_fst.snd.sub (contDiffOn_const (c := a)))
  refine ⟨W, fun z => ∫ s in (0 : ℝ)..1, G z s, hW, inc, ?_, ?_⟩
  · simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hG.parametric_integral hW isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  · intro z hz
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact congrArg (fun L : V →L[ℝ] ℝ => L (z.2 - a))
      (he ⟨hz.1, cv.add_smul_sub_mem ha hz.2 hs⟩)

set_option maxHeartbeats 700000 in
theorem radial_integrand (form : OneForm V) (a x u : V) (t : ℝ)
    (hform : DifferentiableAt ℝ form (a + t • (x - a)))
    (symm : ∀ v w, fderiv ℝ form (a + t • (x - a)) v w =
      fderiv ℝ form (a + t • (x - a)) w v) :
    HasDerivAt (fun s : ℝ => s * form (a + s • (x - a)) u)
      (fderiv ℝ (fun y => form (a + t • (y - a)) (y - a)) x u) t := by
  have hy : HasFDerivAt (fun y => a + t • (y - a)) (t • ContinuousLinearMap.id ℝ V) x :=
    (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
  have hr := (hform.hasFDerivAt.comp x hy).clm_apply ((hasFDerivAt_id x).sub_const a)
  have ht : HasDerivAt (fun s : ℝ => a + s • (x - a)) (x - a) t := by
    simpa using ((hasDerivAt_id' t).smul_const (x - a)).const_add a
  have hd := (hform.hasFDerivAt.comp_hasDerivAt t ht).clm_apply (hasDerivAt_const t u)
  have e := (hasDerivAt_id' t).mul hd
  simp only [Function.comp_def, map_zero, add_zero, Pi.mul_def, one_mul] at e
  change HasDerivAt _ (fderiv ℝ (fun y => (form ∘ fun z => a + t • (z - a)) y (id y - a)) x u) t
  rw [hr.fderiv]
  change HasDerivAt _ (form (a + t • (x - a)) u +
    fderiv ℝ form (a + t • (x - a)) (t • u) (x - a)) t
  rw [map_smul]
  change HasDerivAt _ (form (a + t • (x - a)) u +
    t * fderiv ℝ form (a + t • (x - a)) u (x - a)) t
  rw [symm u (x - a)]
  exact e

end GlobalResolutions.Affine
