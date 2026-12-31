module

public import GlobalResolutions.BarDifferential
public import GlobalResolutions.IgusaLimit
public import GlobalResolutions.ZeroFormSlot

@[expose] public section

/-!
# Regularization of the ordered top coefficient

Evaluate the original signed assignments on a family of first jets.
Both the argument vectors and the affine sample maps can live on a
boundary parameter space. The integral limit retains the multiplication
order and the full shuffle signs.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N d m : ℕ} {q : Fin N → ℕ}

/-- Evaluate a signed shuffle sum on a family of first jets.
The number of extra directions can differ from the number of heights. -/
def jetTop (f : ∀ i, Coefficient E A d (q i)) (r : ℕ) (x : E)
    (v : Fin N ⊕ Fin m → V) (u : Fin N → TangentJet V d) : A :=
  ∑ e : Assignment q m, shuffleWeight r e •
    orderedProduct (fun i y => f i (x, (y i).1) (fun j => (y i).2 (v (e ⟨i, j⟩)))) u

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A d (q i)} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx in
theorem contDiffOn_jetTop (r : ℕ) (v : Fin N ⊕ Fin m → V) :
    ContDiffOn ℝ ∞ (jetTop f r x v) {u | ∀ i, (u i).1 ∈ ordered (d + 1)} := by
  unfold jetTop
  apply ContDiffOn.sum
  intro e _
  apply ContDiffOn.const_smul
  apply contDiffOn_orderedProduct
  intro i
  let S : Set (Fin N → TangentJet V d) := {u | ∀ k, (u k).1 ∈ ordered (d + 1)}
  have hi : ContDiffOn ℝ ∞ (fun u => u i) S :=
    contDiffOn_apply ℝ (fun _ => TangentJet V d) i S
  have hs : ContDiffOn ℝ ∞ (fun t => f i (x, t)) (ordered (d + 1)) :=
    fun _ ht => (hf i).contDiffWithinAt hx ht
  have hp : ContDiffOn ℝ ∞ (fun u => f i (x, (u i).1)) S :=
    hs.comp hi.fst (fun _ hu => hu i)
  have hv : ContDiffOn ℝ ∞ (fun u => fun j => (u i).2 (v (e ⟨i, j⟩))) S :=
    contDiffOn_pi.mpr fun _ => hi.snd.clm_apply contDiffOn_const
  exact (ContinuousAlternatingMap.cpolynomialOn_apply (s := univ)).contDiffOn.comp
    (hp.prodMk hv) (mapsTo_univ _ _)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V}
    [μ.IsAddHaarMeasure] {K : Set V} (r : ℕ) (v : Fin N ⊕ Fin m → V)
    (b : Fin N → ℝ × Times d) (L : Fin N → V →L[ℝ] (ℝ × Times d))
    (hK : IsCompact K) (hz : ∀ t ∈ K, ∀ i, (b i + L i t).2 ∈ cube d)

include hf hx hK hz

theorem integrableOn_jetTop :
    (∀ n, IntegrableOn (fun t => jetTop f r x v (affineSamples (smoothTheta n) b L t)) K μ) ∧
      IntegrableOn (fun t => jetTop f r x v (affineSamples theta b L t)) K μ := by
  exact integrableOn_affineSamples (Φ := fun p => jetTop f r x v p.2) b L hz hK
    ((contDiffOn_jetTop hf hx r v).continuousOn.comp continuousOn_snd (fun _ h => h.2))

theorem tendsto_integral_jetTop [CompleteSpace A] :
    Tendsto (fun n => ∫ t in K, jetTop f r x v (affineSamples (smoothTheta n) b L t) ∂μ)
      atTop (𝓝 (∫ t in K, jetTop f r x v (affineSamples theta b L t) ∂μ)) := by
  exact tendsto_integral_affineSamples (Φ := fun p => jetTop f r x v p.2) b L hz hK
    ((contDiffOn_jetTop hf hx r v).continuousOn.comp continuousOn_snd (fun _ h => h.2))

end GlobalResolutions.Kernel.TimeShuffle.Raw
