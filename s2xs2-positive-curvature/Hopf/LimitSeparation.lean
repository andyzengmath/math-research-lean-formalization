import Hopf.LimitTorus
import Hopf.LimitComparison

/-!
# Separation of distinct Cheeger backgrounds
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {s t α β : ℝ}

theorem parameter_scaled {G H : E → Form} (ha : 0 < α) (hb : 0 < β)
    (h : Homothetic (α • G) (β • H)) : Homothetic G H := by
  obtain ⟨f,g,c,h,hc,he⟩ := h
  refine ⟨f,g,c*α/β,h,by positivity,?_⟩
  intro p hp u v hu hv
  have e := he p hp u v hu hv
  change β * H (f p) _ _ = c * (α * G p u v) at e
  rw [div_mul_eq_mul_div,eq_div_iff hb.ne',mul_comm _ β,e,mul_assoc]

theorem background_iff (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < α) (hb : 0 < β) :
    Homothetic (α • metric s) (β • metric t) ↔ s = t := by
  refine ⟨fun h ↦ parameter_of_homothety hs ht (parameter_scaled ha hb h),?_⟩
  rintro rfl
  have h : Change id id :=
    ⟨fun _ hp ↦ ⟨hp,hp,rfl,rfl⟩,fun _ _ ↦ contDiffAt_id,fun _ _ ↦ contDiffAt_id⟩
  refine ⟨id,id,β/α,h,by positivity,?_⟩
  intro p hp u v hu hv
  rw [fderiv_id]
  change β * metric s p u v = β / α * (α * metric s p u v)
  rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']

/-- Independent neighborhoods of the two backgrounds in the space of tensors.
The scale and both maps may vary with the chosen pair. -/
theorem separate (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < α) (hb : 0 < β) (hne : s ≠ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Near (α • metric s) A δ →
      Near (β • metric t) B δ → ¬Homothetic A B := by
  by_contra! he
  obtain ⟨_,_,_,h,hc,hf,_⟩ := limiting_homothety hs ht ha hb he
  exact hne (hf.parameter h hs ht hc)

/-- Separation from every fixed background at a different Cheeger parameter.
The two deformation parameters are independent. -/
theorem family_separation (ht : 0 ≤ t) (ha : 0 < α) (hne : t ≠ 1/2) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ H, Near (α • metric t) H δ → ∀ τ r, |τ| < ε → |r| < ε →
        Admissible τ r ∧ ¬Homothetic (gForm τ r) H := by
  obtain ⟨δ,hδ,h⟩ := separate (by norm_num : 0 ≤ (1/2 : ℝ)) ht
    (by norm_num : 0 < (3/2 : ℝ)) ha (Ne.symm hne)
  obtain ⟨η,hη,hu⟩ := family_near hδ
  obtain ⟨κ,hκ,hk⟩ := admissible_box
  refine ⟨δ,min η κ,hδ,lt_min hη hκ,?_⟩
  intro H hH τ r hτ hr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hτ
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr
  exact ⟨hk τ r h₂ h₄,h _ _ (hu τ r h₁ h₃) hH⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
