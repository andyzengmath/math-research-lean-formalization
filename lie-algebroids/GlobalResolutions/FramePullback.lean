module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.FrameProjective

@[expose] public section

/-!
# Pulling coordinates back to faces and new parameters
-/

open Set
open scoped ContDiff Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F} {f : F → E}

theorem FrameOn.comp {n : Type*} [Fintype n] {d : ℕ} {P : E → Matrix n n ℝ}
    {C : E → Matrix n (Fin d) ℝ} {D : E → Matrix (Fin d) n ℝ} (h : FrameOn S P C D)
    (hf : ContDiff ℝ ∞ f) (hm : MapsTo f T S) : FrameOn T (P ∘ f) (C ∘ f) (D ∘ f) :=
  ⟨h.1.comp hf hm, h.2.1.comp hf hm, fun _ hz => h.2.2 _ (hm hz)⟩

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem CoordinatesOn.comp {χ : E → A →+* ℝ}
    (h : CoordinatesOn M S χ) (hf : ContDiff ℝ ∞ f) (hm : MapsTo f T S) :
    CoordinatesOn M T (χ ∘ f) := by
  obtain ⟨n, d, i, r, C, D, hi, hs, he, hu⟩ := h
  exact ⟨n, d, i, r, C ∘ f, D ∘ f, hi, hs.comp hf hm, fun _ hz => he _ (hm hz),
    fun v j => (hu v j).comp hf hm⟩

theorem CoordinatesOn.face {p q : ℕ} {ev : E × Times p → A →+* ℝ}
    (h : CoordinatesOn M (S ×ˢ ordered p) ev) (e : Face p q) :
    CoordinatesOn M (S ×ˢ ordered q) (fun z => ev (z.1, e.map z.2)) :=
  h.comp (f := fun z : E × Times q => (z.1, e.map z.2))
    (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))
    (fun _ hz => ⟨hz.1, e.mapsTo_ordered hz.2⟩)

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
