module

public import GlobalResolutions.BarExtension
public import GlobalResolutions.BarParameters
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Smooth changes of parameter on arbitrary chart domains

At a corner each parameter map needs a smooth extension only near that
point. Its values on the parameter set determine the pulled-back family.
-/

open Set
open scoped ContDiff

namespace GlobalResolutions.Kernel.Bar

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

structure SmoothParameter (g : F → E) (Q : Set F) (P : Set E) : Prop where
  maps : MapsTo g Q P
  smooth : ∀ y ∈ Q, ∃ (U : Set F) (G : F → E), IsOpen U ∧ y ∈ U ∧
    ContDiffOn ℝ ∞ G U ∧ EqOn g G (Q ∩ U)

variable {g : F → E} {k : H → F} {P : Set E} {Q : Set F} {R : Set H}

namespace SmoothParameter

theorem of_contDiff (hm : MapsTo g Q P) (hs : ContDiff ℝ ∞ g) :
    SmoothParameter g Q P :=
  ⟨hm, fun y _ => ⟨univ, g, isOpen_univ, mem_univ y, hs.contDiffOn, fun _ _ => rfl⟩⟩

theorem of_extends (hm : MapsTo g Q P) (hs : Extends Q g) :
    SmoothParameter g Q P := by
  obtain ⟨U, G, ho, hQ, hG, he⟩ := hs
  exact ⟨hm, fun _ hy => ⟨U, G, ho, hQ hy, hG, he.mono inter_subset_left⟩⟩

theorem restrict {S : Set E} (h : S ⊆ P) : SmoothParameter id S P :=
  of_contDiff (fun _ hx => h hx) contDiff_id

theorem id (P : Set E) : SmoothParameter _root_.id P P :=
  restrict Subset.rfl

theorem comp (hg : SmoothParameter g Q P) (hk : SmoothParameter k R Q) :
    SmoothParameter (g ∘ k) R P := by
  refine ⟨hg.maps.comp hk.maps, ?_⟩
  intro z hz
  obtain ⟨U, K, hU, hzU, hK, ek⟩ := hk.smooth z hz
  obtain ⟨V, G, hV, hzV, hG, eg⟩ := hg.smooth (K z) (ek ⟨hz, hzU⟩ ▸ hk.maps hz)
  refine ⟨U ∩ K ⁻¹' V, G ∘ K, hK.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hzU, hzV⟩, hG.comp_inter hK, ?_⟩
  intro w hw
  have he := ek ⟨hw.1, hw.2.1⟩
  exact (congrArg g he).trans (eg ⟨he ▸ hk.maps hw.1, hw.2.2⟩)

end SmoothParameter

/-- All ordinary components, including functions, retain joint local extensions. -/
theorem SmoothForms.changeParameter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {p : ℕ} {f : Forms E A p} (hf : SmoothForms P f) (hg : SmoothParameter g Q P) :
    SmoothForms Q (Bar.changeParameter g f) := by
  have hp : SmoothParameter (Prod.map g id) (Q ×ˢ ordered p) (P ×ˢ ordered p) := by
    refine ⟨fun _ hz => ⟨hg.maps hz.1, hz.2⟩, ?_⟩
    intro z hz
    obtain ⟨U, G, hU, hzU, hG, he⟩ := hg.smooth z.1 hz.1
    refine ⟨U ×ˢ univ, Prod.map G id, hU.prod isOpen_univ,
      ⟨hzU, mem_univ _⟩, hG.prodMap contDiffOn_id, ?_⟩
    exact fun _ h => Prod.ext (he ⟨h.1.1, h.2.1⟩) rfl
  intro d
  have hd : SmoothParameter (f d) (P ×ˢ ordered p) univ := ⟨mapsTo_univ _ _, hf d⟩
  exact (hd.comp hp).smooth

end GlobalResolutions.Kernel.Bar
