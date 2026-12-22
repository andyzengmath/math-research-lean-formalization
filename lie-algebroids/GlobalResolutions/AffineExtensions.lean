module

public import GlobalResolutions.AffineRadial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Smooth operations on the relative coefficients

The gluing argument for coefficient integrals applies to one-form
fields and to scalar functions. Extensions need agree with the data
only on the parameter domain times the closed simplex.
-/

open Set
open scoped ContDiff
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Set E} {S : Set V}

theorem extends_differentiable {f : V → F} (hf : Extends S f) :
    DifferentiableOn ℝ f S := by
  obtain ⟨W, g, _, inc, hg, e⟩ := hf
  exact ((hg.differentiableOn (by simp)).mono inc).congr e

theorem extends_slice {f : E × V → F} (hf : Extends (P ×ˢ S) f) {u : E} (hu : u ∈ P) :
    Extends S (fun z => f (u, z)) := by
  obtain ⟨W, g, hW, inc, hg, e⟩ := hf
  let j := fun z : V => (u, z)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  exact ⟨j ⁻¹' W, g ∘ j, hW.preimage hj.continuous, fun _ hz => inc ⟨hu, hz⟩,
    hg.comp hj.contDiffOn (mapsTo_preimage _ _), fun _ hz => e ⟨hu, hz⟩⟩

theorem extends_parameter {f : E → F} (hf : Extends P f) :
    Extends (P ×ˢ S) (fun z => f z.1) := by
  obtain ⟨W, g, hW, inc, hg, e⟩ := hf
  exact ⟨Prod.fst ⁻¹' W, g ∘ Prod.fst, hW.preimage continuous_fst, fun _ hz => inc hz.1,
    hg.comp contDiffOn_fst (mapsTo_preimage _ _), fun _ hz => e hz.1⟩

theorem extends_scale {f : E → ℝ} {g : E → F} (hf : Extends P f) (hg : Extends P g) :
    Extends P (fun z => f z • g z) := by
  obtain ⟨U, F', hU, hu, hF, e⟩ := hf
  obtain ⟨W, G, hW, hw, hG, d⟩ := hg
  exact ⟨U ∩ W, fun z => F' z • G z, hU.inter hW, subset_inter hu hw,
    (hF.mono inter_subset_left).smul (hG.mono inter_subset_right),
    fun _ hz => congrArg₂ (· • ·) (e hz) (d hz)⟩

theorem extends_exp {f : E → ℝ} (hf : Extends P f) :
    Extends P (fun z => Real.exp (f z)) := by
  obtain ⟨U, g, hU, inc, hg, e⟩ := hf
  exact ⟨U, fun z => Real.exp (g z), hU, inc, hg.exp,
    fun _ hz => congrArg Real.exp (e hz)⟩

theorem extends_neg {f : E → F} (hf : Extends P f) :
    Extends P (fun z => -f z) := by
  simpa only [neg_one_smul] using hf.smul (-1)

/-- Smooth extensions of the two corrected one-forms use a common
parameter domain, including on any singular parameter locus. -/
theorem corrected_extends {x y : E → ℝ} {a b u : E → V →L[ℝ] ℝ}
    (hx : Extends P x) (hy : Extends P y)
    (ha : Extends P a) (hb : Extends P b) (hu : Extends P u) :
    Extends P (a + y • u) ∧ Extends P (b - x • u) :=
  ⟨ha.add (extends_scale hy hu), by
    rw [sub_eq_add_neg]
    exact hb.add (extends_neg (extends_scale hx hu))⟩

/-- The one-form primitive has a smooth extension for a single simplex. -/
theorem extends_radial {a : V} {form : OneForm V} (cv : Convex ℝ S)
    (hf : Extends S form) (ha : a ∈ S) :
    Extends S (radial a form) := by
  have hf' : Extends ((univ : Set ℝ) ×ˢ S) (fun z => form z.2) := by
    obtain ⟨W, g, hW, inc, hg, e⟩ := hf
    exact ⟨Prod.snd ⁻¹' W, g ∘ Prod.snd, hW.preimage continuous_snd, fun _ hz => inc hz.2,
      hg.comp contDiffOn_snd (mapsTo_preimage _ _), fun _ hz => e hz.2⟩
  exact extends_slice (radial_extends cv hf' ha) (mem_univ (0 : ℝ))

end GlobalResolutions.Affine
