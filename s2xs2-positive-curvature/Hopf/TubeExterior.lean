import Hopf.TubeSection

/-!
# Ambient estimates inside and outside a fixed normal tube
-/

namespace Hopf.Tube

/-- The ambient image of the open radius-`r` disk in each fiber. -/
def tubeImage {Z X : Type*} {E : Z → Type*} [∀ z, Norm (E z)]
    (Φ : ∀ z, E z → X) (r : ℝ) : Set X :=
  {x | ∃ (z : Z) (w : E z), ‖w‖ < r ∧ Φ z w = x}

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] {Φ : ∀ z, E z → X}
  {G : X × ℝ → ℝ} {r : ℝ}

/-- The compact complement of the tube has a positive lower bound for all small times. -/
theorem exterior_lower_bound (hr : 0 < r) (hG : ∀ x, ContinuousAt G (x, 0))
    (h0 : ∀ x, 0 ≤ G (x, 0)) (hZ : ∀ x, G (x, 0) = 0 → ∃ z, Φ z 0 = x)
    (hU : IsOpen (tubeImage Φ r)) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∉ tubeImage Φ r, ∀ t : ℝ, |t| < b → b ≤ G (x, t) := by
  apply outside (K := (tubeImage Φ r)ᶜ) hU.isClosed_compl.isCompact (fun x _ ↦ hG x)
  intro x hx
  apply lt_of_le_of_ne (h0 x)
  intro he
  obtain ⟨z, hz⟩ := hZ x he.symm
  exact hx ⟨z, 0, by simpa using hr, hz⟩

variable {B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [∀ z, NormedSpace ℝ (E z)] {F : Family E} {A : TubeData B V E F} {d : ℝ} {s : Section E}
  (h : Minimizer A r d s) (hG : ∀ x, ContinuousAt G (x, 0))
  (h0 : ∀ x, 0 ≤ G (x, 0)) (hZ : ∀ x, G (x, 0) = 0 → ∃ z, Φ z 0 = x)
  (hU : IsOpen (tubeImage Φ r))
  (hF : ∀ z t w, (t, w) ∈ A.domain z → F z t w = G (Φ z w, t))

include h hG h0 hZ hU hF

/-- One time interval supports both exterior positivity and quadratic fiber growth. -/
theorem minimizing_on_ambient :
    ∃ δ b : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < b ∧ ∀ t : ℝ, |t| < δ →
      (∀ x ∉ tubeImage Φ r, b ≤ G (x, t)) ∧
      ∀ (z : Z) (w : E z), ‖w‖ < r →
        G (Φ z (s z t), t) + r * ‖w - s z t‖ ^ 2 ≤ G (Φ z w, t) := by
  obtain ⟨b, hb, he⟩ := exterior_lower_bound (h.time.trans_le h.size) hG h0 hZ hU
  refine ⟨min d b, b, lt_min h.time hb, min_le_left _ _, hb, ?_⟩
  intro t ht
  obtain ⟨htd, htb⟩ := lt_min_iff.mp ht
  refine ⟨fun x hx ↦ he x hx t htb, ?_⟩
  intro z w hw
  have eqG (v : E z) (hv : ‖v‖ < r) := hF z t v (h.tube z htd hv)
  simpa only [eqG _ (h.root z t htd).1, eqG w hw] using h.growth z htd hw

/-- Every ambient point admits an interior growth estimate or lies in the positive exterior. -/
theorem minimizing_on_ambient_cases :
    ∃ δ b : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < b ∧ ∀ t : ℝ, |t| < δ → ∀ x : X,
      (∃ (z : Z) (w : E z), ‖w‖ < r ∧ Φ z w = x ∧
        G (Φ z (s z t), t) + r * ‖w - s z t‖ ^ 2 ≤ G (x, t)) ∨
      (x ∉ tubeImage Φ r ∧ b ≤ G (x, t)) := by
  obtain ⟨δ, b, hδ, hd, hb, H⟩ := minimizing_on_ambient h hG h0 hZ hU hF
  refine ⟨δ, b, hδ, hd, hb, ?_⟩
  intro t ht x
  obtain ⟨he, hi⟩ := H t ht
  by_cases hx : x ∈ tubeImage Φ r
  · obtain ⟨z, w, hw, rfl⟩ := hx
    exact Or.inl ⟨z, w, hw, rfl, hi z w hw⟩
  · exact Or.inr ⟨hx, he x hx⟩

end Hopf.Tube
