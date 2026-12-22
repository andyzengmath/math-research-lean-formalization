module

public import GlobalResolutions.OrderedVolume
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Pullback of one form along a parametrized path

Joint evaluation of an alternating map and its vector arguments is polynomial.
Consequently the coefficient is smooth in the parameters and the path jet on
the inverse image of the chart of the original form.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

/-- The point and differential of a path parametrized by the time and cube variables. -/
abbrev PathJet (d : ℕ) :=
  Times (d + 1) × ((ℝ × Times d) →L[ℝ] Times (d + 1))

variable {d r : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Evaluate the form on the time direction followed by the assigned cube directions. -/
def slotEval (f : E × Times (d + 1) → Times (d + 1) [⋀^Fin (r + 1)]→L[ℝ] A)
    (v : Fin r → Times d) (w : E × PathJet d) : A :=
  let u : Fin (r + 1) → ℝ × Times d := Fin.cons (1, 0) (fun j => (0, v j))
  f (w.1, w.2.1) (fun i => w.2.2 (u i))

theorem contDiffOn_slotEval {f : E × Times (d + 1) → Times (d + 1) [⋀^Fin (r + 1)]→L[ℝ] A}
    {W : Set (E × Times (d + 1))} (v : Fin r → Times d) (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (slotEval f v) {w : E × PathJet d | (w.1, w.2.1) ∈ W} := by
  let S : Set (E × PathJet d) := {w | (w.1, w.2.1) ∈ W}
  have hpoint : ContDiffOn ℝ ∞ (fun w : E × PathJet d => f (w.1, w.2.1)) S :=
    hf.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) (fun _ hw => hw)
  let u : Fin (r + 1) → ℝ × Times d := Fin.cons (1, 0) (fun j => (0, v j))
  have ht : ContDiffOn ℝ ∞ (fun w : E × PathJet d => fun i => w.2.2 (u i)) S :=
    contDiffOn_pi.mpr fun _ => contDiffOn_snd.snd.clm_apply contDiffOn_const
  exact (ContinuousAlternatingMap.cpolynomialOn_apply (s := Set.univ)).contDiffOn.comp
    (hpoint.prodMk ht) (Set.mapsTo_univ _ _)

end GlobalResolutions.Kernel
