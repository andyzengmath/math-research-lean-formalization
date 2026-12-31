module

public import GlobalResolutions.ProjectedCommutatorLinear

@[expose] public section

/-!
# The Hom differential on projected columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ)
    (hd : Operator obj grade a x P D) (hf : Operator obj grade b x Q F)
    (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)

include h hd hf hq sq

/-- The signed commutator is a projected map in the next total degree. -/
theorem commutator_map : Morphism obj grade a b (m + 1) x P Q (commutator m D Φ F) where
  congr := by
    intro U V hu hfix he
    obtain ⟨hφ, hp⟩ := h.maps hu hfix
    obtain ⟨hs, hk⟩ := hf.maps hu hfix
    exact (hd.congr hφ hp (h.congr hu hfix he)).sub
      ((h.congr hs hk (hf.congr hu hfix he)).smul _)
  maps := by
    intro U hu hfix
    obtain ⟨hφ, hp⟩ := h.maps hu hfix
    obtain ⟨hs, hk⟩ := hf.maps hu hfix
    obtain ⟨h₁, h₂⟩ := hd.maps hφ hp
    obtain ⟨h₃, h₄⟩ := h.maps hs hk
    exact ⟨h₁.sub (h₃.smul _), h₂.sub (h₄.smul _)⟩
  degree := by
    intro U c r hu hfix su
    obtain ⟨hφ, hp⟩ := h.maps hu hfix
    obtain ⟨hs, hk⟩ := hf.maps hu hfix
    have h₁ := hd.degree hφ hp (h.degree hu hfix su)
    have h₂ := h.degree hs hk (hf.degree hu hfix su)
    rw [show m + r + 1 = m + 1 + r by omega] at h₁
    rw [show m + (r + 1) = m + 1 + r by omega] at h₂
    exact fun d t ht v => Submodule.sub_mem _ (h₁ d t ht v)
      (Submodule.smul_mem _ ((-1 : ℝ) ^ m) (h₂ d t ht v))
  linear := fun {_ _ _ _} hu hfix su hv => h.commutator_linear hd hf hq sq hu hfix su hv

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
