import Hopf.CoeffPathRate

/-!
# Metric variation of the induced angular entries
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {z : Anchor}

private theorem d_first {f : Param → ℝ} {p : Param} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (t,p.2)) (d eU f p) p.1 := by
  have he : HasDerivAt (fun t ↦ (t,p.2)) eU p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq p.1 he rfl

private theorem d_second {f : Param → ℝ} {p : Param} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (p.1,t)) (d eV f p) p.2 := by
  have he : HasDerivAt (fun t ↦ (p.1,t)) eV p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq p.2 he rfl

/-- Only the tilt derivative of the linear metric coefficient is needed. -/
private theorem quadratic_entry {I : Param → ℝ} {L R : ℝ → ℝ} {l : ℝ}
    (hi : ContDiffAt ℝ ∞ I 0)
    (hr : ∀ p : Param, HasDerivAt (fun t ↦ I (t,p.2)) (L p.2 + 2*p.1*R p.2) p.1)
    (hl : HasDerivAt L l 0) : changeCoeff I = R 0 + l := by
  have eq : d eU I =ᶠ[𝓝 0] fun p ↦ L p.2 + 2*p.1*R p.2 :=
    (eventually_diff hi).mono fun p hp ↦ (d_first hp).unique (hr p)
  have hd := (smooth_d hi eU).differentiableAt (by simp)
  have he := hd.congr_of_eventuallyEq eq.symm
  have h₁ := d_first he
  have h₂ := d_second he
  have h₃ := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (R 0)).const_add (L 0))
  have h₄ : HasDerivAt (fun t ↦ L t + 2*0*R t) l 0 := by simpa using hl
  rw [changeCoeff,d_congr eq eU,d_congr eq eV,h₁.unique h₃,h₂.unique h₄]
  ring

def entryJet (c s a b k : ℝ) (v : Four) (i j y : Param) : ℝ :=
  angularEntry c a b k i j + (heightEntry c s a b (graphTilt v y) i j +
    mixedEntry c s a b j (graphTilt v i) + mixedEntry c s a b i (graphTilt v j))

attribute [local irreducible] along across graphPoint

theorem ModeData.induced {a b k : Vec → ℝ} (h : ModeData g P Q a b k) (hz : z ∈ anchors)
    (v : Four) (i j y : Param)
    (hi : ContDiffAt ℝ ∞ (fun p ↦ rayEntry g z v p i j y) 0) :
    changeCoeff (fun p ↦ rayEntry g z v p i j y) =
      entryJet (cAxis (anglePoint z y)) (sAxis (anglePoint z y)) (a z.2) (b z.2) (k z.2)
        v i j y := by
  let f (s : ℝ) := graphPoint z v s y
  let u (q : Param) (s : ℝ) := d q (graphPoint z v s) y
  let L (s : ℝ) := P (f s) (u i s) (u j s)
  let R (s : ℝ) := Q (f s) (u i s) (u j s)
  have hv := anglePoint_mem hz y
  have hs := ((h.first_smooth hv.1).differentiableAt (by simp)).hasFDerivAt
  have hf := hs.comp_hasDerivAt_of_eq 0 (graphPoint_rate z v y) (graphPoint_initial z v y).symm
  have hl := (hf.clm_apply (graphPoint_d_rate z v i y)).clm_apply (graphPoint_d_rate z v j y)
  rw [quadratic_entry (L := L) (R := R) hi (fun p ↦
    h.derivative (f p.2) (u i p.2) (u j p.2) p.1) hl]
  dsimp only [R,u,f,Function.comp_apply]
  rw [graphPoint_initial,graphPoint_initial_d hz,graphPoint_initial_d hz, h.angular hv]
  simp only [add_apply]
  rw [h.first_symm hv.1 (across z _) (along _ _)]
  have same : across z = across (anglePoint z y) := by unfold across; rfl
  rw [same, h.height hv,h.mixed hv,h.mixed hv]
  rfl

end Hopf.Ambient.Reduction.Auxiliary
