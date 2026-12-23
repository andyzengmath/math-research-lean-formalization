import Hopf.LimitChange
import Hopf.LimitDistortion
import Hopf.LimitCompact

/-!
# Passage from uniform tensor comparison to a limiting homothety
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {G H A B : E → Form} {a b K δ s t : ℝ}

theorem Homothetic.approx (h : Homothetic A B)
    (hG : Joined G) (hH : Joined H) (ha : 0 < a) (hb : 0 < b)
    (hA : Near (a • G) A δ) (hB : Near (b • H) B δ)
    (hK : 0 < K) (hδ : 0 ≤ δ) (hd : δ < 1) (he : 1+δ ≤ K^2 * (1-δ)) :
    Approx G H K := by
  obtain ⟨f,g,c,hm,hc,hp⟩ := h
  let k := Real.sqrt (c*a/b)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hinv : Real.sqrt (c⁻¹*b/a) = k⁻¹ := by
    rw [show c⁻¹*b/a = (c*a/b)⁻¹ by field_simp, Real.sqrt_inv]
  refine ⟨f,g,k,hk,hm.maps,?_⟩
  intro x y hx hy
  have h₁ := distortion ha hb hc hK hδ hd he hG hA hB (fun _ ↦ hm.map) hm.smooth
    (fun p h u hu ↦ hp p h u u hu hu) x y hx hy
  have h₂ := distortion hb ha (inv_pos.mpr hc) hK hδ hd he hH hB hA
    (fun _ ↦ hm.swap.map) hm.backward (fun p h u hu ↦ hp.swap hm hc p h u u hu hu)
    (f x) (f y) (hm.map hx) (hm.map hy)
  rw [hm.left hx,hm.left hy,hinv,mul_left_comm] at h₂
  exact ⟨h₁,(le_inv_mul_iff₀ hk).mp h₂⟩

theorem tolerance {K : ℝ} (hK : 1 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 1+δ ≤ K^2 * (1-δ) := by
  have h₁ : 0 < K^2 - 1 := by nlinarith
  have h₂ : 0 < K^2 + 1 := by positivity
  refine ⟨(K^2-1)/(K^2+1),div_pos h₁ h₂,(div_lt_one h₂).mpr (by linarith),?_⟩
  apply le_of_eq
  field_simp
  ring

/-- If arbitrary small neighborhoods contain a homothetic pair, the backgrounds
themselves have a smooth homothety and the corresponding distance identity. -/
theorem limiting_homothety (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ δ : ℝ, 0 < δ → ∃ A B,
      Near (a • metric s) A δ ∧ Near (b • metric t) B δ ∧ Homothetic A B) :
    ∃ (f g : E → E) (c : ℝ), Change f g ∧ 0 < c ∧ Scales s t c f ∧
      Pulls (metric s) (metric t) c f := by
  obtain ⟨_,_,hG⟩ := cheeger_bounds hs
  obtain ⟨_,_,hH⟩ := cheeger_bounds ht
  have h' (K : ℝ) (hK : 1 < K) : Approx (metric s) (metric t) K := by
    obtain ⟨δ,hδ,hd,he⟩ := tolerance hK
    obtain ⟨A,B,hA,hB,hm⟩ := h δ hδ
    exact hm.approx hG.joined hH.joined ha hb hA hB (zero_lt_one.trans hK) hδ.le hd he
  obtain ⟨f,g,k,_,hk,_,hm,hf,hg,he⟩ := compact_comparison hG hH h'
  have hx : Scales s t (k^2) f := by
    intro x y hx hy
    rw [he _ _ hx hy,mul_pow]
  have hp := sq_pos_of_pos hk
  have hu := change_of_distance hs ht hp hm hf hg hx
  exact ⟨_,_,_,hu,hp,hx.extended,hx.extended.pulls hs ht hu⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
